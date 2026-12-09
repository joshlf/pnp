/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CELS18Case1Downward

/-!
# Superconstant Multilinear Depth Hierarchy (`CELS '18` Theorems 13 & 16, Corollaries 14–15)

This module completes the inductive proof of `CELS '18` Theorem 16 and deduces Theorem 13 and
Corollaries 14–15 for small-depth syntactically multilinear arithmetic circuits over every field
`F`, following Suryajith Chillara, Christian Engels, Nutan Limaye, and Srikanth Srinivasan,
*"A Near-Optimal Depth-Hierarchy Theorem for Small-Depth Multilinear Circuits"*, *Proc. 59th IEEE
Symposium on Foundations of Computer Science (FOCS 2018)*, `https://doi.org/10.1109/focs.2018.00092`
(OA `arXiv:1804.02520`):

1. **Sub-Segment Conditioning & Induced Family (`Section 1`):**
   - `segInHalf`, `patchSubsegs`, `multiSeg_cond_subsegs`, `subSegFamily`, `subConstRestr`, and
     exact relative-rank transfer (`subSeg_relrk_term_le`).
2. **Inductive Step — Cases 2 & 3 (`Section 2`, `CELS '18` §5.2.2–§5.2.3 & Claim 22):**
   - `cels_thm16_case2` (`Claim 22` averaging -> `m/8` dense sub-segments of density `≥ 1/8`).
   - `cels_case3b_M_prime_ge` (exact `256 * k ^ 5` divisor verification for Case 3b) and
     `cels_thm16_case3` (heavy-factor Cases 3a & 3b).
3. **Main Hierarchy Theorems (`Section 3`, `CELS '18` Thm. 16, Thm. 13, Cor. 14–15):**
   - `cels_thm16`: full inductive relative-rank tail bound with explicit positive exponent `P.q`.
   - `cels_thm13`: `exp(P.q / (2 * Δ)) / 3 < C.size` for any product-depth `≤ Δ` multilinear
     circuit computing `celsPoly F P.m Δ` over any field `F`.
   - `cels_cor14`: superconstant product-depth hierarchy separating `O(n_Δ)` at product-depth
     `Δ + 1` from `exp(Ω(n_Δ^{1/Δ} / Δ))` at product-depth `Δ` (with explicit `CELSParams`
     witnesses).
   - `cels_cor15`: consecutive alternating-depth hierarchy separating depth `Δ + 1` from depth `Δ`
     for both even `Δ = 2Δ'` and odd `Δ = 2Δ' + 1` (via disjoint-variable irreducibility of
     `celsOddPoly`).
-/

namespace PNP.CELS18SuperconstantDepthHierarchy

open scoped BigOperators
open Matrix
open PNP.AlgebraicNaturalProofsCore
open PNP.MultilinearFormulaAndLogProdCore
open PNP.PartialDerivMatrixRankBounds
open PNP.ConstDepthMultilinearCircuitCore
open PNP.CELS18SeriesParallelMultilinearCore
open PNP.CELS18BaseCase
open PNP.CELS18Case1Downward

/-!
## Section 1. Sub-Segment Conditioning and Induced Sub-Segment Family
-/

/-- Indicator for whether a single-segment sample selected half `b ∈ {0, 1}` (`E_1` or `E_2`). -/
def segInHalf {m d : Nat} (b : Fin 2) : SegSample m d → Bool
  | .inl _ => decide (b = 0)
  | .inr (.inl _) => decide (b = 1)
  | .inr (.inr _) => false

/-- Probability that a single segment selects half `b` equals `1 / 3`. -/
theorem segProbSpace_inHalf {m : Nat} (hm : 1 ≤ m) (d : Nat) (b : Fin 2) :
    (segProbSpace hm d).probOfEvent (fun s => segInHalf b s = true) = 1 / 3 := by
  unfold FinProbSpace.probOfEvent segProbSpace; dsimp only
  rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
  rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
  · have h1 : ∑ ω : CELSRestrSample m d,
        (if segInHalf (0 : Fin 2) (.inl ω) = true then segSampleProb m d (.inl ω) else 0) = 1 / 3 := by
      simp only [segInHalf, decide_true, ↓reduceIte, segSampleProb, ← Finset.mul_sum,
        celsSampleProb_sum_one hm d, mul_one]
    have h2 : ∑ ω : CELSRestrSample m d,
        (if segInHalf (0 : Fin 2) (.inr (.inl ω)) = true then segSampleProb m d (.inr (.inl ω)) else 0) = 0 := by
      simp [segInHalf]
    have h3 : ∑ p : Fin (celsNumVars m d) × Fin (celsNumVars m d),
        (if segInHalf (0 : Fin 2) (.inr (.inr p)) = true then segSampleProb m d (.inr (.inr p)) else 0) = 0 := by
      simp [segInHalf]
    rw [h1, h2, h3]; ring
  · have h1 : ∑ ω : CELSRestrSample m d,
        (if segInHalf (1 : Fin 2) (.inl ω) = true then segSampleProb m d (.inl ω) else 0) = 0 := by
      simp [segInHalf]
    have h2 : ∑ ω : CELSRestrSample m d,
        (if segInHalf (1 : Fin 2) (.inr (.inl ω)) = true then segSampleProb m d (.inr (.inl ω)) else 0) = 1 / 3 := by
      simp only [segInHalf, decide_true, ↓reduceIte, segSampleProb, ← Finset.mul_sum,
        celsSampleProb_sum_one hm d, mul_one]
    have h3 : ∑ p : Fin (celsNumVars m d) × Fin (celsNumVars m d),
        (if segInHalf (1 : Fin 2) (.inr (.inr p)) = true then segSampleProb m d (.inr (.inr p)) else 0) = 0 := by
      simp [segInHalf]
    rw [h1, h2, h3]; ring

/-- Pack a sub-segment sample vector `ωs : Fin m → SegSample m d` into half `b` of `SegSample m (d + 1)`. -/
def segPackSub {m d : Nat} (b : Fin 2) (ωs : Fin m → SegSample m d) : SegSample m (d + 1) :=
  if b = 0 then .inl ωs else .inr (.inl ωs)

/-- Extract the underlying `Fin m → SegSample m d` from a half-`b` sample `s : SegSample m (d + 1)`. -/
def segUnpackSub {m d : Nat} (s : SegSample m (d + 1)) (defS : Fin m → SegSample m d) :
    Fin m → SegSample m d :=
  match s with
  | .inl ω₁ => ω₁
  | .inr (.inl ω₂) => ω₂
  | .inr (.inr _) => defS

private theorem segPackSub_inHalf {m d : Nat} (b : Fin 2) (ωs : Fin m → SegSample m d) :
    segInHalf b (segPackSub b ωs) = true := by
  fin_cases b <;> simp [segPackSub, segInHalf]

private theorem segPackSub_unpack {m d : Nat} {b : Fin 2} {s : SegSample m (d + 1)}
    (h : segInHalf b s = true) (defS : Fin m → SegSample m d) :
    segPackSub b (segUnpackSub s defS) = s := by
  cases s with
  | inl ω₁ =>
      have hb : b = 0 := by simpa [segInHalf] using h
      subst hb; rfl
  | inr r =>
      cases r with
      | inl ω₂ =>
          have hb : b = 1 := by simpa [segInHalf] using h
          subst hb; rfl
      | inr _ => simp [segInHalf] at h

private theorem segUnpackSub_pack {m d : Nat} (b : Fin 2) (ωs defS : Fin m → SegSample m d) :
    segUnpackSub (segPackSub b ωs) defS = ωs := by
  fin_cases b <;> rfl

private theorem segSampleProb_pack {m d : Nat} (b : Fin 2) (ωs : Fin m → SegSample m d) :
    segSampleProb m (d + 1) (segPackSub b ωs) =
      (1 / 3 : ℝ) * ∏ ℓ : Fin m, segSampleProb m d (ωs ℓ) := by
  have hcs : celsSampleProb m (d + 1) ωs = ∏ ℓ : Fin m, segSampleProb m d (ωs ℓ) := by
    simp only [celsSampleProb]
    refine Finset.prod_congr rfl fun ℓ _ => ?_
    cases ωs ℓ with
    | inl _ => rfl
    | inr r => cases r <;> rfl
  rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
  · simp only [segPackSub, ↓reduceIte, segSampleProb, hcs]
  · simp only [segPackSub, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, segSampleProb, hcs]

/-- Evaluating `celsSampleToRestr` at depth `d + 1` on a top-level segment recovers `segSampleToRestr`. -/
theorem celsSampleToRestr_succ_topSeg {m : Nat} (hm : 1 ≤ m) (d : Nat)
    (ω : CELSRestrSample m (d + 1)) (ℓ : Fin m) (u : Fin (2 * celsNumVars m d)) :
    celsSampleToRestr m hm (d + 1) ω (celsTopSegEmb m d ℓ u) = segSampleToRestr m hm d (ω ℓ) u := by
  obtain ⟨b, x, rfl⟩ := segHalfEmb_cover hm d u
  rw [celsTopSegEmb_segHalfEmb, celsSampleToRestr_halfEmb, segSampleToRestr_halfEmb]
  cases ω ℓ with
  | inl ω₁ => fin_cases b <;> simp
  | inr r =>
      cases r with
      | inl ω₂ => fin_cases b <;> simp
      | inr p => fin_cases b <;> simp

/-- Overwrite the `M'` sub-segments indexed by `E : Fin M' ↪ (Fin M × Fin m)` inside `ω_out` with
the sub-segment samples `ω' : Fin M' → SegSample m d`. -/
noncomputable def patchSubsegs {m d M M' : Nat} (hm : 1 ≤ m)
    (E : Fin M' ↪ (Fin M × Fin m)) (b : Fin M → Fin 2)
    (ω_out : Fin M → SegSample m (d + 1)) (ω' : Fin M' → SegSample m d) :
    Fin M → SegSample m (d + 1) :=
  let defS : Fin m → SegSample m d := fun _ =>
    .inr (.inr (⟨0, celsNumVars_pos hm d⟩, ⟨0, celsNumVars_pos hm d⟩))
  fun j =>
    if segInHalf (b j) (ω_out j) = true then
      segPackSub (b j) fun ℓ =>
        if h : ∃ k : Fin M', E k = (j, ℓ) then ω' (Classical.choose h)
        else segUnpackSub (ω_out j) defS ℓ
    else ω_out j

/-- Zero-division sub-segment conditioning lemma: for any `J_act ⊆ Fin M`, any injection
`E : Fin M' ↪ Fin M × Fin m` landing inside `J_act`, and any exterior predicate `P_out` invariant
under `patchSubsegs E b`, bounding the inner `multiSegProbSpace hm d M'` probability by `B`
bounds the joint event probability by `B * Pr[P_out ∧ ∀ j ∈ J_act, segInHalf (b j) (ω j)]`. -/
theorem multiSeg_cond_subsegs {m d M M' : Nat} (hm : 1 ≤ m)
    (J_act : Finset (Fin M)) (b : Fin M → Fin 2)
    (E : Fin M' ↪ (Fin M × Fin m)) (hE_act : ∀ k : Fin M', (E k).1 ∈ J_act)
    (P_out Ev : (Fin M → SegSample m (d + 1)) → Prop) [DecidablePred P_out] [DecidablePred Ev]
    (hP_inv : ∀ ω_out ω', (∀ j ∈ J_act, segInHalf (b j) (ω_out j) = true) →
      (P_out (patchSubsegs hm E b ω_out ω') ↔ P_out ω_out))
    {B : ℝ} (_hB : 0 ≤ B)
    (hcond : ∀ ω_out : Fin M → SegSample m (d + 1),
      P_out ω_out → (∀ j ∈ J_act, segInHalf (b j) (ω_out j) = true) →
      (multiSegProbSpace hm d M').probOfEvent (fun ω' => Ev (patchSubsegs hm E b ω_out ω')) ≤ B) :
    (multiSegProbSpace hm (d + 1) M).probOfEvent
        (fun ω => P_out ω ∧ (∀ j ∈ J_act, segInHalf (b j) (ω j) = true) ∧ Ev ω) ≤
      B * (multiSegProbSpace hm (d + 1) M).probOfEvent
        (fun ω => P_out ω ∧ ∀ j ∈ J_act, segInHalf (b j) (ω j) = true) := by
  classical
  let defS : Fin m → SegSample m d := fun _ =>
    .inr (.inr (⟨0, celsNumVars_pos hm d⟩, ⟨0, celsNumVars_pos hm d⟩))
  let EImg : Finset (Fin M × Fin m) := Finset.univ.image E
  let OutPairTy := ∀ p : {p : Fin M × Fin m // p.1 ∈ J_act ∧ p ∉ EImg}, SegSample m d
  let OutSegTy := ∀ j : {j : Fin M // j ∉ J_act}, SegSample m (d + 1)
  let OutTy := OutPairTy × OutSegTy
  let extOut : OutTy → (Fin M → SegSample m (d + 1)) := fun o j =>
    if hj : j ∈ J_act then
      segPackSub (b j) fun ℓ =>
        if hE : (j, ℓ) ∈ EImg then defS ℓ else o.1 ⟨(j, ℓ), hj, hE⟩
    else o.2 ⟨j, hj⟩
  let mkω : OutTy × (Fin M' → SegSample m d) → (Fin M → SegSample m (d + 1)) :=
    fun p => patchSubsegs hm E b (extOut p.1) p.2
  have hmk_act : ∀ o ω', ∀ j ∈ J_act, segInHalf (b j) (mkω (o, ω') j) = true := by
    intro o ω' j hj
    have hex : segInHalf (b j) (extOut o j) = true := by
      simp only [extOut, hj, ↓reduceDIte, segPackSub_inHalf]
    simp only [mkω, patchSubsegs, hex, ↓reduceIte, segPackSub_inHalf]
  have hmk_eval_in : ∀ o ω' (k : Fin M'),
      segUnpackSub (mkω (o, ω') (E k).1) defS (E k).2 = ω' k := by
    intro o ω' k
    have hj : (E k).1 ∈ J_act := hE_act k
    have hex : segInHalf (b (E k).1) (extOut o (E k).1) = true := by
      simp only [extOut, hj, ↓reduceDIte, segPackSub_inHalf]
    simp only [mkω, patchSubsegs, hex, ↓reduceIte, segUnpackSub_pack]
    have hEx : ∃ k' : Fin M', E k' = ((E k).1, (E k).2) := ⟨k, rfl⟩
    simp only [hEx, ↓reduceDIte]
    have hkeq : Classical.choose hEx = k := E.injective (Classical.choose_spec hEx)
    rw [hkeq]
  have hmk_eval_outpair : ∀ o ω' (p : {p : Fin M × Fin m // p.1 ∈ J_act ∧ p ∉ EImg}),
      segUnpackSub (mkω (o, ω') p.1.1) defS p.1.2 = o.1 p := by
    intro o ω' ⟨⟨j, ℓ⟩, hj, hne⟩
    have hex : segInHalf (b j) (extOut o j) = true := by
      simp only [extOut, hj, ↓reduceDIte, segPackSub_inHalf]
    have hnex : ¬ ∃ k : Fin M', E k = (j, ℓ) := by
      rintro ⟨k, hk⟩; exact hne (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩)
    change segUnpackSub (patchSubsegs hm E b (extOut o) ω' j) defS ℓ = o.1 ⟨(j, ℓ), hj, hne⟩
    simp only [patchSubsegs, hex, ↓reduceIte, segUnpackSub_pack, hnex, ↓reduceDIte]
    simp only [extOut, hj, ↓reduceDIte, segUnpackSub_pack, hne]
  have hmk_eval_outseg : ∀ o ω' (j : {j : Fin M // j ∉ J_act}), mkω (o, ω') j.1 = o.2 j := by
    intro o ω' ⟨j, hj⟩
    have h1 : ∀ ℓ, ¬ ∃ k : Fin M', E k = (j, ℓ) := by
      rintro ℓ ⟨k, hk⟩
      have hfst : (E k).1 = j := congrArg Prod.fst hk
      exact hj (hfst ▸ hE_act k)
    simp only [mkω, patchSubsegs, extOut, hj, ↓reduceDIte]
    by_cases hinh : segInHalf (b j) (o.2 ⟨j, hj⟩) = true
    · simp only [hinh, ↓reduceIte]
      have hfun : (fun ℓ => if h : ∃ k : Fin M', E k = (j, ℓ) then ω' (Classical.choose h)
          else segUnpackSub (o.2 ⟨j, hj⟩) defS ℓ) = segUnpackSub (o.2 ⟨j, hj⟩) defS := by
        funext ℓ; simp only [h1 ℓ, ↓reduceDIte]
      rw [hfun, segPackSub_unpack hinh]
    · simp only [hinh, Bool.false_eq_true, ↓reduceIte]
  have hmk_inj : Function.Injective mkω := by
    intro ⟨o₁, ω₁⟩ ⟨o₂, ω₂⟩ heq
    apply Prod.ext
    · apply Prod.ext
      · funext p
        rw [← hmk_eval_outpair o₁ ω₁ p, ← hmk_eval_outpair o₂ ω₂ p, heq]
      · funext j
        rw [← hmk_eval_outseg o₁ ω₁ j, ← hmk_eval_outseg o₂ ω₂ j, heq]
    · funext k
      change ω₁ k = ω₂ k
      rw [← hmk_eval_in o₁ ω₁ k, ← hmk_eval_in o₂ ω₂ k, heq]
  let wOut : OutTy → ℝ := fun o =>
    (1 / 3 : ℝ) ^ J_act.card *
    (∏ p : {p : Fin M × Fin m // p.1 ∈ J_act ∧ p ∉ EImg}, segSampleProb m d (o.1 p)) *
    (∏ j : {j : Fin M // j ∉ J_act}, segSampleProb m (d + 1) (o.2 j))
  have hwOut_nn : ∀ o, 0 ≤ wOut o := fun o =>
    mul_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => segSampleProb_nonneg m d _))
      (Finset.prod_nonneg fun _ _ => segSampleProb_nonneg m (d + 1) _)
  have hprob_mk : ∀ o ω',
      (multiSegProbSpace hm (d + 1) M).prob (mkω (o, ω')) =
        wOut o * (multiSegProbSpace hm d M').prob ω' := by
    intro o ω'
    change (∏ j : Fin M, segSampleProb m (d + 1) (mkω (o, ω') j)) = _
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin M => j ∈ J_act)]
    have hout_seg : ∏ j ∈ Finset.univ.filter (fun j : Fin M => j ∉ J_act),
        segSampleProb m (d + 1) (mkω (o, ω') j) =
        ∏ j : {j : Fin M // j ∉ J_act}, segSampleProb m (d + 1) (o.2 j) := by
      rw [Finset.prod_subtype (Finset.univ.filter (fun j : Fin M => j ∉ J_act))
        (p := fun j : Fin M => j ∉ J_act) (fun j => by simp)]
      refine Finset.prod_congr rfl fun j _ => by rw [hmk_eval_outseg]
    have hin_seg : ∏ j ∈ Finset.univ.filter (fun j : Fin M => j ∈ J_act),
        segSampleProb m (d + 1) (mkω (o, ω') j) =
        (1 / 3 : ℝ) ^ J_act.card *
        (∏ p : {p : Fin M × Fin m // p.1 ∈ J_act ∧ p ∉ EImg}, segSampleProb m d (o.1 p)) *
        (multiSegProbSpace hm d M').prob ω' := by
      have hfilt : Finset.univ.filter (fun j : Fin M => j ∈ J_act) = J_act := by ext j; simp
      rw [hfilt]
      have heach : ∀ j ∈ J_act,
          segSampleProb m (d + 1) (mkω (o, ω') j) =
            (1 / 3 : ℝ) * ∏ ℓ : Fin m, segSampleProb m d (segUnpackSub (mkω (o, ω') j) defS ℓ) := by
        intro j hj
        have h1 := segPackSub_unpack (hmk_act o ω' j hj) defS
        conv_lhs => rw [← h1]
        have hpack : segSampleProb m (d + 1) (segPackSub (b j) (segUnpackSub (mkω (o, ω') j) defS)) =
            (1 / 3 : ℝ) * ∏ ℓ : Fin m, segSampleProb m d (segUnpackSub (mkω (o, ω') j) defS ℓ) := by
          have := segSampleProb_pack (b j) (segUnpackSub (mkω (o, ω') j) defS)
          exact this
        exact hpack
      rw [Finset.prod_congr rfl heach, Finset.prod_mul_distrib, Finset.prod_const,
        ← Finset.prod_product']
      rw [← Finset.prod_filter_mul_prod_filter_not (J_act ×ˢ (Finset.univ : Finset (Fin m)))
        (fun p : Fin M × Fin m => p ∈ EImg)]
      have hpart1 : ∏ p ∈ (J_act ×ˢ (Finset.univ : Finset (Fin m))).filter (fun p => p ∈ EImg),
          segSampleProb m d (segUnpackSub (mkω (o, ω') p.1) defS p.2) =
          (multiSegProbSpace hm d M').prob ω' := by
        have hEeq : (J_act ×ˢ (Finset.univ : Finset (Fin m))).filter (fun p => p ∈ EImg) = EImg := by
          ext p; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true, EImg,
            Finset.mem_image, true_and]
          constructor
          · exact And.right
          · rintro ⟨k, rfl⟩; exact ⟨hE_act k, k, rfl⟩
        rw [hEeq, Finset.prod_image (fun k₁ _ k₂ _ h => E.injective h)]
        change (∏ k : Fin M', segSampleProb m d (segUnpackSub (mkω (o, ω') (E k).1) defS (E k).2)) =
          ∏ k : Fin M', segSampleProb m d (ω' k)
        refine Finset.prod_congr rfl fun k _ => by rw [hmk_eval_in]
      have hpart2 : ∏ p ∈ (J_act ×ˢ (Finset.univ : Finset (Fin m))).filter (fun p => p ∉ EImg),
          segSampleProb m d (segUnpackSub (mkω (o, ω') p.1) defS p.2) =
          ∏ p : {p : Fin M × Fin m // p.1 ∈ J_act ∧ p ∉ EImg}, segSampleProb m d (o.1 p) := by
        rw [Finset.prod_subtype _ (p := fun p : Fin M × Fin m => p.1 ∈ J_act ∧ p ∉ EImg)
          (fun p => by simp)]
        refine Finset.prod_congr rfl fun p _ => by rw [hmk_eval_outpair]
      rw [hpart1, hpart2]; ring
    rw [hin_seg, hout_seg]; dsimp only [wOut]; ring
  let GoodOut : Finset OutTy := Finset.univ.filter fun o => P_out (extOut o)
  have himg_base : (Finset.univ.filter fun ω => P_out ω ∧ ∀ j ∈ J_act, segInHalf (b j) (ω j) = true) =
      (GoodOut ×ˢ (Finset.univ : Finset (Fin M' → SegSample m d))).image mkω := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_product,
      GoodOut]
    constructor
    · intro ⟨hP, hact⟩
      let o1 : OutPairTy := fun p => segUnpackSub (ω p.1.1) defS p.1.2
      let o2 : OutSegTy := fun j => ω j.1
      let ω' : Fin M' → SegSample m d := fun k => segUnpackSub (ω (E k).1) defS (E k).2
      have hmk_eq : mkω ((o1, o2), ω') = ω := by
        funext j
        by_cases hj : j ∈ J_act
        · have h1 := segPackSub_unpack (hmk_act (o1, o2) ω' j hj) defS
          have h2 := segPackSub_unpack (hact j hj) defS
          rw [← h1, ← h2]; congr 1; funext ℓ
          by_cases hE : (j, ℓ) ∈ EImg
          · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hE
            have hk1 : (E k).1 = j := congrArg Prod.fst hk
            have hk2 : (E k).2 = ℓ := congrArg Prod.snd hk
            rw [← hk1, ← hk2, hmk_eval_in]
          · exact hmk_eval_outpair (o1, o2) ω' ⟨(j, ℓ), hj, hE⟩
        · exact hmk_eval_outseg (o1, o2) ω' ⟨j, hj⟩
      refine ⟨((o1, o2), ω'), ⟨?_, trivial⟩, hmk_eq⟩
      have hext_act : ∀ j ∈ J_act, segInHalf (b j) (extOut (o1, o2) j) = true := fun j hj => by
        simp only [extOut, hj, ↓reduceDIte, segPackSub_inHalf]
      have hP_patch : P_out (patchSubsegs hm E b (extOut (o1, o2)) ω') := by
        change P_out (mkω ((o1, o2), ω')); rwa [hmk_eq]
      exact (hP_inv (extOut (o1, o2)) ω' hext_act).mp hP_patch
    · rintro ⟨⟨o, ω'⟩, ⟨ho, _⟩, rfl⟩
      have hext_act : ∀ j ∈ J_act, segInHalf (b j) (extOut o j) = true := fun j hj => by
        simp only [extOut, hj, ↓reduceDIte, segPackSub_inHalf]
      exact ⟨(hP_inv (extOut o) ω' hext_act).mpr ho, hmk_act o ω'⟩
  have himg_ev : (Finset.univ.filter fun ω => P_out ω ∧ (∀ j ∈ J_act, segInHalf (b j) (ω j) = true) ∧ Ev ω) =
      ((GoodOut ×ˢ (Finset.univ : Finset (Fin M' → SegSample m d))).filter fun p => Ev (mkω p)).image mkω := by
    ext ω
    rw [Finset.mem_filter]
    constructor
    · intro ⟨_, hP, hact, hEv⟩
      have hmem : ω ∈ (GoodOut ×ˢ Finset.univ).image mkω := by
        rw [← himg_base]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP, hact⟩
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hmem
      exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hEv⟩, rfl⟩
    · intro hmem
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hmem
      obtain ⟨hpG, hEv⟩ := Finset.mem_filter.mp hp
      have hbase : mkω p ∈ (GoodOut ×ˢ (Finset.univ : Finset (Fin M' → SegSample m d))).image mkω :=
        Finset.mem_image.mpr ⟨p, hpG, rfl⟩
      rw [← himg_base] at hbase
      obtain ⟨_, hP, hact⟩ := Finset.mem_filter.mp hbase
      exact ⟨Finset.mem_univ _, hP, hact, hEv⟩
  unfold FinProbSpace.probOfEvent
  rw [himg_ev, himg_base,
    Finset.sum_image (fun p₁ _ p₂ _ h => hmk_inj h),
    Finset.sum_image (fun p₁ _ p₂ _ h => hmk_inj h),
    Finset.sum_filter, Finset.sum_product, Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_le_sum fun o ho => ?_
  have hext_act : ∀ j ∈ J_act, segInHalf (b j) (extOut o j) = true := fun j hj => by
    simp only [extOut, hj, ↓reduceDIte, segPackSub_inHalf]
  have hc := hcond (extOut o) (Finset.mem_filter.mp ho).2 hext_act
  have hL : ∑ ω' : Fin M' → SegSample m d,
      (if Ev (mkω (o, ω')) then (multiSegProbSpace hm (d + 1) M).prob (mkω (o, ω')) else 0) =
      wOut o * (multiSegProbSpace hm d M').probOfEvent (fun ω' => Ev (patchSubsegs hm E b (extOut o) ω')) := by
    unfold FinProbSpace.probOfEvent
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω' _ => ?_
    rw [hprob_mk o ω']
    by_cases hEv : Ev (patchSubsegs hm E b (extOut o) ω')
    · simp only [mkω, hEv, ↓reduceIte]
    · simp only [mkω, hEv, ↓reduceIte, mul_zero]
  have hR : ∑ ω' : Fin M' → SegSample m d, (multiSegProbSpace hm (d + 1) M).prob (mkω (o, ω')) = wOut o := by
    simp_rw [hprob_mk o, ← Finset.mul_sum, (multiSegProbSpace hm d M').sum_one, mul_one]
  rw [hL, hR]
  calc wOut o * _ ≤ wOut o * B := mul_le_mul_of_nonneg_left hc (hwOut_nn o)
    _ = B * wOut o := mul_comm _ _

/-- Embedding of sub-segment `k : Fin M'` into `Fin n` via
`G.emb (E k).1 ∘ segHalfEmb (b _) ∘ celsTopSegEmb (E k).2`. -/
def subSegEmb {m d M M' n : Nat} (G : SegFamily m (d + 1) M n)
    (b : Fin M → Fin 2) (E : Fin M' ↪ (Fin M × Fin m)) (k : Fin M') :
    Fin (2 * celsNumVars m d) ↪ Fin n :=
  ((celsTopSegEmb m d (E k).2).trans (segHalfEmb m (d + 1) (b (E k).1))).trans (G.emb (E k).1)

/-- Induced sub-segment family `SegFamily m d M' n` for a factor variable set `V₀` after fixing
exterior coordinates to `ω_out`. -/
noncomputable def subSegFamily {m d M M' n : Nat} (hm : 1 ≤ m)
    (G : SegFamily m (d + 1) M n) (V₀ : Finset (Fin n))
    (b : Fin M → Fin 2) (E : Fin M' ↪ (Fin M × Fin m))
    (ω_out : Fin M → SegSample m (d + 1)) : SegFamily m d M' n where
  emb := subSegEmb G b E
  disjoint_segs := by
    intro k₁ k₂ hne
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp hv₁
    obtain ⟨u₂, _, heq⟩ := Finset.mem_image.mp hv₂
    by_cases hj : (E k₁).1 = (E k₂).1
    · have hℓ : (E k₁).2 ≠ (E k₂).2 := fun h2 => hne (E.injective (Prod.ext hj h2))
      have heq1 : G.emb (E k₁).1 (segHalfEmb m (d + 1) (b (E k₁).1) (celsTopSegEmb m d (E k₁).2 u₁)) =
          G.emb (E k₁).1 (segHalfEmb m (d + 1) (b (E k₁).1) (celsTopSegEmb m d (E k₂).2 u₂)) := by
        simpa [subSegEmb, hj] using heq.symm
      have hu := (segHalfEmb m (d + 1) (b (E k₁).1)).injective ((G.emb (E k₁).1).injective heq1)
      exact Finset.disjoint_left.mp (celsTopSegEmb_disjoint hℓ)
        (Finset.mem_image.mpr ⟨u₁, Finset.mem_univ _, rfl⟩)
        (Finset.mem_image.mpr ⟨u₂, Finset.mem_univ _, hu.symm⟩)
    · exact Finset.disjoint_left.mp (G.disjoint_segs hj)
        (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
        (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, heq⟩)
  activeLocal k := Finset.univ.filter fun u => subSegEmb G b E k u ∈ G.activeSet (E k).1 ∩ V₀
  yExt := (G.liveY hm ω_out ∩ V₀) \ (Finset.univ.biUnion fun k : Fin M' => Finset.univ.image (subSegEmb G b E k))
  zExt := (G.liveZ hm ω_out ∩ V₀) \ (Finset.univ.biUnion fun k : Fin M' => Finset.univ.image (subSegEmb G b E k))
  disjoint_yzExt := (G.disjoint_liveYZ hm ω_out).mono
    (Finset.sdiff_subset.trans Finset.inter_subset_left)
    (Finset.sdiff_subset.trans Finset.inter_subset_left)
  disjoint_yExt_segs k := by
    rw [Finset.disjoint_left]; intro v hv hvk
    exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hvk⟩)
  disjoint_zExt_segs k := by
    rw [Finset.disjoint_left]; intro v hv hvk
    exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hvk⟩)

/-- Induced partial constant restriction `Fin n → Option F` fixing all variables outside the `M'`
active sub-segments and `yExt' ∪ zExt'` to their constants (or `0` for inactive variables). -/
noncomputable def subConstRestr {F : Type} [Zero F] [One F] {m d M M' n : Nat} (hm : 1 ≤ m)
    (G : SegFamily m (d + 1) M n) (V₀ : Finset (Fin n))
    (b : Fin M → Fin 2) (E : Fin M' ↪ (Fin M × Fin m))
    (ω_out : Fin M → SegSample m (d + 1)) : Fin n → Option F :=
  let G' := subSegFamily hm G V₀ b E ω_out
  let SubU := Finset.univ.biUnion fun k : Fin M' => Finset.univ.image (subSegEmb G b E k)
  fun v =>
    if v ∈ SubU ∨ v ∈ G'.yExt ∨ v ∈ G'.zExt then none
    else match G.toVarRestr hm ω_out v with
      | .one => some 1
      | _ => some 0

private theorem toVarRestr_patchSubsegs_in {m d M M' n : Nat} (hm : 1 ≤ m)
    (G : SegFamily m (d + 1) M n) (b : Fin M → Fin 2)
    (E : Fin M' ↪ (Fin M × Fin m)) (ω_out : Fin M → SegSample m (d + 1))
    (hact : ∀ k : Fin M', segInHalf (b (E k).1) (ω_out (E k).1) = true)
    (ω' : Fin M' → SegSample m d) (k : Fin M') (u : Fin (2 * celsNumVars m d)) :
    G.toVarRestr hm (patchSubsegs hm E b ω_out ω') (subSegEmb G b E k u) =
      segSampleToRestr m hm d (ω' k) u := by
  change G.toVarRestr hm (patchSubsegs hm E b ω_out ω')
    (G.emb (E k).1 (segHalfEmb m (d + 1) (b (E k).1) (celsTopSegEmb m d (E k).2 u))) = _
  rw [G.toVarRestr_emb]
  have hinh := hact k
  have hpatch : patchSubsegs hm E b ω_out ω' (E k).1 =
      segPackSub (b (E k).1) fun ℓ =>
        if h : ∃ k' : Fin M', E k' = ((E k).1, ℓ) then ω' (Classical.choose h)
        else segUnpackSub (ω_out (E k).1)
          (fun _ => .inr (.inr (⟨0, celsNumVars_pos hm d⟩, ⟨0, celsNumVars_pos hm d⟩))) ℓ := by
    simp only [patchSubsegs, hinh, ↓reduceIte]
  rw [hpatch, segSampleToRestr_halfEmb]
  have hex : ∃ k' : Fin M', E k' = ((E k).1, (E k).2) := ⟨k, rfl⟩
  have hkeq : Classical.choose hex = k := E.injective (Classical.choose_spec hex)
  let ωs : CELSRestrSample m (d + 1) := fun ℓ =>
    if h : ∃ k' : Fin M', E k' = ((E k).1, ℓ) then ω' (Classical.choose h)
    else segUnpackSub (ω_out (E k).1)
      (fun _ => .inr (.inr (⟨0, celsNumVars_pos hm d⟩, ⟨0, celsNumVars_pos hm d⟩))) ℓ
  rcases (show b (E k).1 = 0 ∨ b (E k).1 = 1 by omega) with hbk | hbk
  · simp only [hbk, segPackSub, ↓reduceIte]
    change celsSampleToRestr m hm (d + 1) ωs (celsTopSegEmb m d (E k).2 u) = _
    rw [celsSampleToRestr_succ_topSeg]
    simp only [ωs, hex, ↓reduceDIte, hkeq]
  · simp only [hbk, segPackSub, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
    change celsSampleToRestr m hm (d + 1) ωs (celsTopSegEmb m d (E k).2 u) = _
    rw [celsSampleToRestr_succ_topSeg]
    simp only [ωs, hex, ↓reduceDIte, hkeq]

private theorem toVarRestr_patchSubsegs_out {m d M M' n : Nat} (hm : 1 ≤ m)
    (G : SegFamily m (d + 1) M n) (b : Fin M → Fin 2)
    (E : Fin M' ↪ (Fin M × Fin m)) (ω_out : Fin M → SegSample m (d + 1))
    (ω' : Fin M' → SegSample m d) {v : Fin n}
    (hv : v ∉ Finset.univ.biUnion fun k : Fin M' => Finset.univ.image (subSegEmb G b E k)) :
    G.toVarRestr hm (patchSubsegs hm E b ω_out ω') v = G.toVarRestr hm ω_out v := by
  unfold SegFamily.toVarRestr
  by_cases hex : ∃ j : Fin M, ∃ u : Fin (2 * celsNumVars m (d + 1)), G.emb j u = v
  · simp only [hex, ↓reduceDIte]
    set j := Classical.choose hex
    set u := Classical.choose (Classical.choose_spec hex)
    have heq : G.emb j u = v := Classical.choose_spec (Classical.choose_spec hex)
    by_cases hinh : segInHalf (b j) (ω_out j) = true
    · obtain ⟨β, x, hu_eq⟩ := segHalfEmb_cover hm (d + 1) u
      rw [← hu_eq]
      let defS : Fin m → SegSample m d :=
        fun _ => .inr (.inr (⟨0, celsNumVars_pos hm d⟩, ⟨0, celsNumVars_pos hm d⟩))
      let ωsL : CELSRestrSample m (d + 1) := fun ℓ =>
        if h : ∃ k : Fin M', E k = (j, ℓ) then ω' (Classical.choose h)
        else segUnpackSub (ω_out j) defS ℓ
      let ωsR : CELSRestrSample m (d + 1) := segUnpackSub (ω_out j) defS
      have hpatch : patchSubsegs hm E b ω_out ω' j = segPackSub (b j) ωsL := by
        simp only [patchSubsegs, hinh, ↓reduceIte, ωsL, defS]
      have horig : segPackSub (b j) ωsR = ω_out j := segPackSub_unpack hinh defS
      rw [hpatch]
      conv_rhs => rw [← horig]
      rw [segSampleToRestr_halfEmb, segSampleToRestr_halfEmb]
      by_cases hβ : β = b j
      · subst hβ
        have hnd : 0 < 2 * celsNumVars m d := by have := celsNumVars_pos hm d; omega
        have hxlt : x.val < m * (2 * celsNumVars m d) := by
          have h1 : x.val < 2 * m * celsNumVars m d := (celsNumVars_succ m d) ▸ x.isLt
          linarith
        let ℓ : Fin m := ⟨x.val / (2 * celsNumVars m d),
          Nat.div_lt_of_lt_mul (by linarith)⟩
        let u₀ : Fin (2 * celsNumVars m d) := ⟨x.val % (2 * celsNumVars m d), Nat.mod_lt _ hnd⟩
        have hx_eq : celsTopSegEmb m d ℓ u₀ = x := by
          apply Fin.ext
          change (x.val / (2 * celsNumVars m d)) * (2 * celsNumVars m d) +
            x.val % (2 * celsNumVars m d) = x.val
          have := Nat.div_add_mod x.val (2 * celsNumVars m d); linarith
        have hnex : ¬ ∃ k : Fin M', E k = (j, ℓ) := by
          rintro ⟨k, hk⟩
          apply hv
          refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, Finset.mem_image.mpr ⟨u₀, Finset.mem_univ _, ?_⟩⟩
          have hk1 : (E k).1 = j := congrArg Prod.fst hk
          have hk2 : (E k).2 = ℓ := congrArg Prod.snd hk
          change G.emb (E k).1 (segHalfEmb m (d + 1) (b (E k).1) (celsTopSegEmb m d (E k).2 u₀)) = v
          rw [hk1, hk2, hx_eq, hu_eq, heq]
        rw [← hx_eq]
        rcases (show b j = 0 ∨ b j = 1 by omega) with hbj | hbj
        · simp only [hbj, segPackSub, ↓reduceIte]
          change celsSampleToRestr m hm (d + 1) ωsL (celsTopSegEmb m d ℓ u₀) =
            celsSampleToRestr m hm (d + 1) ωsR (celsTopSegEmb m d ℓ u₀)
          rw [celsSampleToRestr_succ_topSeg, celsSampleToRestr_succ_topSeg]
          simp only [ωsL, ωsR, hnex, ↓reduceDIte]
        · simp only [hbj, segPackSub, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
          change celsSampleToRestr m hm (d + 1) ωsL (celsTopSegEmb m d ℓ u₀) =
            celsSampleToRestr m hm (d + 1) ωsR (celsTopSegEmb m d ℓ u₀)
          rw [celsSampleToRestr_succ_topSeg, celsSampleToRestr_succ_topSeg]
          simp only [ωsL, ωsR, hnex, ↓reduceDIte]
      · rcases (show b j = 0 ∨ b j = 1 by omega) with hbj | hbj <;>
          rcases (show β = 0 ∨ β = 1 by omega) with hβv | hβv
        · exact absurd (hβv.trans hbj.symm) hβ
        · rw [hbj, hβv]; rfl
        · rw [hbj, hβv]; rfl
        · exact absurd (hβv.trans hbj.symm) hβ
    · have hps : patchSubsegs hm E b ω_out ω' j = ω_out j := by
        unfold patchSubsegs
        exact ite_eq_right_iff.mpr fun h => absurd h hinh
      rw [hps]
  · simp only [hex, ↓reduceDIte]

private theorem subSeg_totalVars_in {m d M M' n : Nat} (hm : 1 ≤ m)
    (G : SegFamily m (d + 1) M n) (V₀ : Finset (Fin n))
    (b : Fin M → Fin 2) (E : Fin M' ↪ (Fin M × Fin m))
    (ω_out : Fin M → SegSample m (d + 1)) (k : Fin M') (u : Fin (2 * celsNumVars m d)) :
    let G' := subSegFamily hm G V₀ b E ω_out
    subSegEmb G b E k u ∈ G'.totalVars ↔ subSegEmb G b E k u ∈ G.totalVars ∧ subSegEmb G b E k u ∈ V₀ := by
  intro G'
  have hv : subSegEmb G b E k u ∈ Finset.univ.biUnion fun k' : Fin M' => Finset.univ.image (subSegEmb G b E k') :=
    Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩⟩
  constructor
  · intro h1
    rcases Finset.mem_union.mp h1 with h12 | hz
    · rcases Finset.mem_union.mp h12 with ha | hy
      · obtain ⟨k', _, hmem'⟩ := Finset.mem_biUnion.mp ha
        have hkk' : k' = k := by
          by_contra hne
          exact Finset.disjoint_left.mp (G'.disjoint_segs hne)
            (Finset.image_subset_image (Finset.subset_univ _) hmem')
            (Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩)
        subst hkk'
        obtain ⟨u', hu', heq⟩ := Finset.mem_image.mp hmem'
        have huu' : u' = u := (subSegEmb G b E k').injective heq
        subst huu'
        have hf := (Finset.mem_filter.mp hu').2
        exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨(E k').1, Finset.mem_univ _, (Finset.mem_inter.mp hf).1⟩)),
          (Finset.mem_inter.mp hf).2⟩
      · exfalso; exact (Finset.mem_sdiff.mp hy).2 hv
    · exfalso; exact (Finset.mem_sdiff.mp hz).2 hv
  · rintro ⟨htvG, hvp0⟩
    have hseg_in : subSegEmb G b E k u ∈ G.segSet (E k).1 :=
      Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
    have hactG : subSegEmb G b E k u ∈ G.activeSet (E k).1 := by
      rcases Finset.mem_union.mp htvG with h12 | hz
      · rcases Finset.mem_union.mp h12 with ha | hy
        · obtain ⟨j', _, hmem'⟩ := Finset.mem_biUnion.mp ha
          have hjj' : j' = (E k).1 := by
            by_contra hne
            exact Finset.disjoint_left.mp (G.disjoint_segs hne)
              (Finset.image_subset_image (Finset.subset_univ _) hmem') hseg_in
          subst hjj'; exact hmem'
        · exfalso; exact Finset.disjoint_left.mp (G.disjoint_yExt_segs (E k).1) hy hseg_in
      · exfalso; exact Finset.disjoint_left.mp (G.disjoint_zExt_segs (E k).1) hz hseg_in
    refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, ?_⟩))
    exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_inter.mpr ⟨hactG, hvp0⟩⟩, rfl⟩

private theorem subSeg_liveY_eq {m d M M' n : Nat} (hm : 1 ≤ m)
    (G : SegFamily m (d + 1) M n) (V₀ : Finset (Fin n))
    (b : Fin M → Fin 2) (E : Fin M' ↪ (Fin M × Fin m))
    (ω_out : Fin M → SegSample m (d + 1))
    (hact : ∀ k : Fin M', segInHalf (b (E k).1) (ω_out (E k).1) = true)
    (ω' : Fin M' → SegSample m d) :
    (subSegFamily hm G V₀ b E ω_out).liveY hm ω' = G.liveY hm (patchSubsegs hm E b ω_out ω') ∩ V₀ := by
  classical
  let G' := subSegFamily hm G V₀ b E ω_out
  let ω := patchSubsegs hm E b ω_out ω'
  change G'.liveY hm ω' = G.liveY hm ω ∩ V₀
  let SubU : Finset (Fin n) := Finset.univ.biUnion fun k : Fin M' => Finset.univ.image (subSegEmb G b E k)
  ext v
  by_cases hv : v ∈ SubU
  · obtain ⟨k, _, hvk⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hvk
    have hrv : G'.toVarRestr hm ω' (subSegEmb G b E k u) = G.toVarRestr hm ω (subSegEmb G b E k u) := by
      change G'.toVarRestr hm ω' (G'.emb k u) = _
      rw [G'.toVarRestr_emb, toVarRestr_patchSubsegs_in hm G b E ω_out hact ω' k u]
    have htv := subSeg_totalVars_in hm G V₀ b E ω_out k u
    simp only [SegFamily.liveY, VarRestr.ySet, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
      true_and, hrv]
    have htv' : subSegEmb G b E k u ∈ G'.totalVars ↔ subSegEmb G b E k u ∈ G.totalVars ∧ subSegEmb G b E k u ∈ V₀ := htv
    tauto
  · have hrv_out : G.toVarRestr hm ω v = G.toVarRestr hm ω_out v :=
      toVarRestr_patchSubsegs_out hm G b E ω_out ω' hv
    have hnex : ¬ ∃ k : Fin M', ∃ u : Fin (2 * celsNumVars m d), G'.emb k u = v := by
      rintro ⟨k, u, rfl⟩
      exact hv (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩⟩)
    simp only [SegFamily.liveY, VarRestr.ySet, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hy', _⟩
      unfold SegFamily.toVarRestr at hy'
      simp only [hnex, ↓reduceDIte] at hy'
      by_cases hvy : v ∈ G'.yExt
      · have hmv := (Finset.mem_sdiff.mp hvy).1
        have hly := Finset.mem_inter.mp (Finset.mem_inter.mp hmv).1
        exact ⟨⟨by rw [hrv_out]; exact (Finset.mem_filter.mp hly.1).2, hly.2⟩, (Finset.mem_inter.mp hmv).2⟩
      · simp only [hvy, ↓reduceIte] at hy'; split_ifs at hy'
    · rintro ⟨⟨hy, htv⟩, hvp0⟩
      have hvy : v ∈ G'.yExt := Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr
        ⟨Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [← hrv_out]⟩, htv⟩, hvp0⟩, hv⟩
      exact ⟨G'.toVarRestr_yExt hm ω' hvy, Finset.mem_union_left _ (Finset.mem_union_right _ hvy)⟩

private theorem subSeg_liveZ_eq {m d M M' n : Nat} (hm : 1 ≤ m)
    (G : SegFamily m (d + 1) M n) (V₀ : Finset (Fin n))
    (b : Fin M → Fin 2) (E : Fin M' ↪ (Fin M × Fin m))
    (ω_out : Fin M → SegSample m (d + 1))
    (hact : ∀ k : Fin M', segInHalf (b (E k).1) (ω_out (E k).1) = true)
    (ω' : Fin M' → SegSample m d) :
    (subSegFamily hm G V₀ b E ω_out).liveZ hm ω' = G.liveZ hm (patchSubsegs hm E b ω_out ω') ∩ V₀ := by
  classical
  let G' := subSegFamily hm G V₀ b E ω_out
  let ω := patchSubsegs hm E b ω_out ω'
  change G'.liveZ hm ω' = G.liveZ hm ω ∩ V₀
  let SubU : Finset (Fin n) := Finset.univ.biUnion fun k : Fin M' => Finset.univ.image (subSegEmb G b E k)
  ext v
  by_cases hv : v ∈ SubU
  · obtain ⟨k, _, hvk⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hvk
    have hrv : G'.toVarRestr hm ω' (subSegEmb G b E k u) = G.toVarRestr hm ω (subSegEmb G b E k u) := by
      change G'.toVarRestr hm ω' (G'.emb k u) = _
      rw [G'.toVarRestr_emb, toVarRestr_patchSubsegs_in hm G b E ω_out hact ω' k u]
    have htv := subSeg_totalVars_in hm G V₀ b E ω_out k u
    simp only [SegFamily.liveZ, VarRestr.zSet, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
      true_and, hrv]
    have htv' : subSegEmb G b E k u ∈ G'.totalVars ↔ subSegEmb G b E k u ∈ G.totalVars ∧ subSegEmb G b E k u ∈ V₀ := htv
    tauto
  · have hrv_out : G.toVarRestr hm ω v = G.toVarRestr hm ω_out v :=
      toVarRestr_patchSubsegs_out hm G b E ω_out ω' hv
    have hnex : ¬ ∃ k : Fin M', ∃ u : Fin (2 * celsNumVars m d), G'.emb k u = v := by
      rintro ⟨k, u, rfl⟩
      exact hv (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩⟩)
    simp only [SegFamily.liveZ, VarRestr.zSet, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hz', _⟩
      unfold SegFamily.toVarRestr at hz'
      simp only [hnex, ↓reduceDIte] at hz'
      by_cases hvy : v ∈ G'.yExt
      · simp only [hvy, ↓reduceIte] at hz'; cases hz'
      · by_cases hvz : v ∈ G'.zExt
        · have hmv := (Finset.mem_sdiff.mp hvz).1
          have hlz := Finset.mem_inter.mp (Finset.mem_inter.mp hmv).1
          exact ⟨⟨by rw [hrv_out]; exact (Finset.mem_filter.mp hlz.1).2, hlz.2⟩, (Finset.mem_inter.mp hmv).2⟩
        · simp only [hvy, hvz, ↓reduceIte] at hz'; cases hz'
    · rintro ⟨⟨hz, htv⟩, hvp0⟩
      have hvz : v ∈ G'.zExt := Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr
        ⟨Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [← hrv_out]⟩, htv⟩, hvp0⟩, hv⟩
      exact ⟨G'.toVarRestr_zExt hm ω' hvz, Finset.mem_union_right _ hvz⟩

/-- **Exact Sub-Segment Relative-Rank Transfer:**
for any product term `t = (c, fs)` containing a factor `p₀ = (Φ₀.terms, V₀) ∈ fs`, the relative
rank of `t | ρ` under `ω = patchSubsegs E b ω_out ω'` is bounded above by the relative rank of
`applyConstRestrTree r_out Φ₀` under the induced sub-segment family `G' = subSegFamily ...`. -/
theorem subSeg_relrk_term_le {F : Type} [Field F] {m d M M' n : Nat} (hm : 1 ≤ m)
    (G : SegFamily m (d + 1) M n) (c : F)
    (fs : List (List (RawProdML F n d) × Finset (Fin n)))
    (ht : RawProdML.IsValid (d := d + 1) (c, fs))
    (p₀ : List (RawProdML F n d) × Finset (Fin n)) (hp₀ : p₀ ∈ fs)
    (b : Fin M → Fin 2) (E : Fin M' ↪ (Fin M × Fin m))
    (ω_out : Fin M → SegSample m (d + 1))
    (hact : ∀ k : Fin M', segInHalf (b (E k).1) (ω_out (E k).1) = true)
    (ω' : Fin M' → SegSample m d) :
    let G' := subSegFamily hm G p₀.2 b E ω_out
    let r_out : Fin n → Option F := subConstRestr hm G p₀.2 b E ω_out
    let Φ₀ : SumMLTree F n d := ⟨p₀.1, fun t ht' => ((ht.2 p₀ hp₀).2 t ht').1⟩
    let ω := patchSubsegs hm E b ω_out ω'
    relrk (G.liveY hm ω) (G.liveZ hm ω) ((G.toVarRestr hm ω).apply (RawProdML.eval (d := d + 1) (c, fs))) ≤
      relrk (G'.liveY hm ω') (G'.liveZ hm ω')
        ((G'.toVarRestr hm ω').apply (applyConstRestrTree r_out Φ₀).eval) := by
  classical
  intro G' r_out Φ₀ ω
  let SubU : Finset (Fin n) := Finset.univ.biUnion fun k : Fin M' => Finset.univ.image (subSegEmb G b E k)
  have hliveY : G'.liveY hm ω' = G.liveY hm ω ∩ p₀.2 :=
    subSeg_liveY_eq hm G p₀.2 b E ω_out hact ω'
  have hliveZ : G'.liveZ hm ω' = G.liveZ hm ω ∩ p₀.2 :=
    subSeg_liveZ_eq hm G p₀.2 b E ω_out hact ω'
  -- Step 2: `(G'.toVarRestr ω').apply (applyConstRestrTree r_out Φ₀).eval` agrees with
  -- `killOutside (G'.liveY ∪ G'.liveZ) ((G.toVarRestr ω).apply Φ₀.eval)` on every `v ∈ p₀.2`
  have hΦ₀_dep : DependsOnlyOn Φ₀.eval p₀.2 := by
    unfold SumMLTree.eval
    have haux : ∀ ls : List (RawProdML F n d),
        (∀ t ∈ ls, DependsOnlyOn (RawProdML.eval t) p₀.2) →
        DependsOnlyOn (ls.map RawProdML.eval).sum p₀.2 := by
      intro ls; induction ls with
      | nil => intro _; simpa using dependsOnlyOn_zero (R := F) p₀.2
      | cons a tl ih =>
          intro h; simp only [List.map_cons, List.sum_cons]
          exact dependsOnlyOn_add (h a List.mem_cons_self)
            (ih fun b hb => h b (List.mem_cons_of_mem a hb))
    exact haux p₀.1 fun t ht' =>
      dependsOnlyOn_mono ((ht.2 p₀ hp₀).2 t ht').2 (RawProdML.eval_dependsOnlyOn t ((ht.2 p₀ hp₀).2 t ht').1)
  have hkill_eq :
      killOutside (G'.liveY hm ω' ∪ G'.liveZ hm ω')
        ((G'.toVarRestr hm ω').apply (applyConstRestrTree r_out Φ₀).eval) =
      killOutside (G'.liveY hm ω' ∪ G'.liveZ hm ω') ((G.toVarRestr hm ω).apply Φ₀.eval) := by
    rw [applyConstRestrTree_eval]
    let K := G'.liveY hm ω' ∪ G'.liveZ hm ω'
    let f₁ : MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Fin n) F :=
      (killOutside K).comp ((G'.toVarRestr hm ω').apply.comp (MvPolynomial.aeval (constSubst r_out)))
    let f₂ : MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Fin n) F :=
      (killOutside K).comp (G.toVarRestr hm ω).apply
    change f₁ Φ₀.eval = f₂ Φ₀.eval
    have hX_agree : ∀ v ∈ p₀.2, f₁ (MvPolynomial.X v) = f₂ (MvPolynomial.X v) := by
      intro v hvp0
      simp only [f₁, f₂, AlgHom.comp_apply, MvPolynomial.aeval_X]
      by_cases hvSub : v ∈ SubU
      · obtain ⟨k, _, hvk⟩ := Finset.mem_biUnion.mp hvSub
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hvk
        have hrn : r_out (subSegEmb G b E k u) = none := by
          dsimp only [r_out, subConstRestr]; split_ifs <;> first | rfl | tauto
        have hrv : G'.toVarRestr hm ω' (subSegEmb G b E k u) = G.toVarRestr hm ω (subSegEmb G b E k u) := by
          change G'.toVarRestr hm ω' (G'.emb k u) = _
          rw [G'.toVarRestr_emb, toVarRestr_patchSubsegs_in hm G b E ω_out hact ω' k u]
        simp only [constSubst, hrn, VarRestr.apply, MvPolynomial.aeval_X, hrv]
      · by_cases hvY : v ∈ G'.yExt
        · have hrn : r_out v = none := by
            dsimp only [r_out, subConstRestr]; split_ifs <;> first | rfl | tauto
          have hrv' : G'.toVarRestr hm ω' v = .keepY := G'.toVarRestr_yExt hm ω' hvY
          have hrv : G.toVarRestr hm ω v = .keepY := by
            rw [toVarRestr_patchSubsegs_out hm G b E ω_out ω' hvSub]
            exact (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hvY).1).1).1).2
          simp only [constSubst, hrn, VarRestr.apply, MvPolynomial.aeval_X, hrv', hrv]
        · by_cases hvZ : v ∈ G'.zExt
          · have hrn : r_out v = none := by
              dsimp only [r_out, subConstRestr]; split_ifs <;> first | rfl | tauto
            have hrv' : G'.toVarRestr hm ω' v = .keepZ := G'.toVarRestr_zExt hm ω' hvZ
            have hrv : G.toVarRestr hm ω v = .keepZ := by
              rw [toVarRestr_patchSubsegs_out hm G b E ω_out ω' hvSub]
              exact (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hvZ).1).1).1).2
            simp only [constSubst, hrn, VarRestr.apply, MvPolynomial.aeval_X, hrv', hrv]
          · have hvNotK : v ∉ K := by
              intro hvK
              have htv : v ∈ G'.totalVars := by
                rcases Finset.mem_union.mp hvK with hy | hz
                · exact (Finset.mem_inter.mp hy).2
                · exact (Finset.mem_inter.mp hz).2
              rcases Finset.mem_union.mp htv with h12 | hz
              · rcases Finset.mem_union.mp h12 with ha | hy
                · obtain ⟨k, _, hmk⟩ := Finset.mem_biUnion.mp ha
                  exact hvSub (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _,
                    Finset.image_subset_image (Finset.subset_univ _) hmk⟩)
                · exact hvY hy
              · exact hvZ hz
            have hrv_out : G.toVarRestr hm ω v = G.toVarRestr hm ω_out v :=
              toVarRestr_patchSubsegs_out hm G b E ω_out ω' hvSub
            have hrout : r_out v = match G.toVarRestr hm ω_out v with | .one => some 1 | _ => some 0 := by
              dsimp only [r_out, subConstRestr]; split_ifs <;> first | rfl | tauto
            dsimp only [constSubst]
            rw [hrout]
            cases hval : G.toVarRestr hm ω_out v with
            | zero =>
                simp only [VarRestr.apply, killOutside, MvPolynomial.aeval_X, hrv_out, hval, map_zero]
            | one =>
                simp only [VarRestr.apply, killOutside, MvPolynomial.aeval_X, hrv_out, hval, map_one]
            | keepY =>
                simp only [VarRestr.apply, killOutside, MvPolynomial.aeval_X, hrv_out, hval, map_zero,
                  hvNotK, ↓reduceIte]
            | keepZ =>
                simp only [VarRestr.apply, killOutside, MvPolynomial.aeval_X, hrv_out, hval, map_zero,
                  hvNotK, ↓reduceIte]
    have hsum : Φ₀.eval = ∑ μ ∈ Φ₀.eval.support, MvPolynomial.monomial μ (Φ₀.eval.coeff μ) :=
      MvPolynomial.as_sum Φ₀.eval
    rw [hsum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    rw [MvPolynomial.monomial_eq, map_mul, map_mul, ← MvPolynomial.algebraMap_eq,
      AlgHom.commutes, AlgHom.commutes]
    congr 1
    unfold Finsupp.prod
    rw [map_prod, map_prod]
    refine Finset.prod_congr rfl fun v hv => ?_
    rw [map_pow, map_pow, hX_agree v (hΦ₀_dep μ hμ v (Finsupp.mem_support_iff.mp hv))]
  have hrel_eq : relrk (G.liveY hm ω ∩ p₀.2) (G.liveZ hm ω ∩ p₀.2) ((G.toVarRestr hm ω).apply Φ₀.eval) =
      relrk (G'.liveY hm ω') (G'.liveZ hm ω')
        ((G'.toVarRestr hm ω').apply (applyConstRestrTree r_out Φ₀).eval) := by
    rw [← hliveY, ← hliveZ, ← relrk_killOutside_eq (G'.liveY hm ω') (G'.liveZ hm ω'),
      ← hkill_eq, relrk_killOutside_eq]
  rw [← hrel_eq]
  -- Step 3: `relrk (t | ρ) ≤ relrk (Φ₀ | ρ)` via `relrk_blockProd_apply_le`
  let ps : List (Finset (Fin n) × MvPolynomial (Fin n) F) :=
    fs.map fun p => (p.2, (p.1.map RawProdML.eval).sum)
  have hdep_ps : ∀ q ∈ ps, DependsOnlyOn q.2 q.1 := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    have haux : ∀ ls : List (RawProdML F n d),
        (∀ t ∈ ls, DependsOnlyOn (RawProdML.eval t) p.2) →
        DependsOnlyOn (ls.map RawProdML.eval).sum p.2 := by
      intro ls; induction ls with
      | nil => intro _; simpa using dependsOnlyOn_zero (R := F) p.2
      | cons a tl ih =>
          intro h; simp only [List.map_cons, List.sum_cons]
          exact dependsOnlyOn_add (h a List.mem_cons_self)
            (ih fun b hb => h b (List.mem_cons_of_mem a hb))
    exact haux p.1 fun t ht' =>
      dependsOnlyOn_mono ((ht.2 p hp).2 t ht').2 (RawProdML.eval_dependsOnlyOn t ((ht.2 p hp).2 t ht').1)
  have hdisj_ps : (ps.map Prod.fst).Pairwise Disjoint := by
    have : ps.map Prod.fst = fs.map Prod.snd := by rw [List.map_map]; rfl
    rw [this]; exact ht.1
  have heq_t : (G.toVarRestr hm ω).apply (RawProdML.eval (d := d + 1) (c, fs)) =
      MvPolynomial.C c * (G.toVarRestr hm ω).apply (ps.map Prod.snd).prod := by
    simp only [RawProdML.eval, map_mul, VarRestr.apply, MvPolynomial.aeval_C, ps, List.map_map]; rfl
  rw [heq_t]
  refine le_trans (relrk_C_mul_le _ _ _ _) ?_
  refine le_trans (relrk_blockProd_apply_le (G.liveY hm ω) (G.liveZ hm ω) (G.toVarRestr hm ω) ps hdisj_ps hdep_ps) ?_
  let U := (ps.map Prod.fst).foldr (· ∪ ·) ∅
  have hden1 : (1 : ℝ) ≤ Real.sqrt ((2 : ℝ) ^ ((G.liveY hm ω \ U).card + (G.liveZ hm ω \ U).card)) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (one_le_pow₀ (by norm_num))
  refine le_trans (div_le_self (List.prod_nonneg fun x hx => by
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx; exact relrk_nonneg _ _ _) hden1) ?_
  have hmem_ps : (p₀.2, Φ₀.eval) ∈ ps := List.mem_map.mpr ⟨p₀, hp₀, rfl⟩
  have hprod_le_mem : ∀ (qs : List (Finset (Fin n) × MvPolynomial (Fin n) F))
      (q₀ : Finset (Fin n) × MvPolynomial (Fin n) F), q₀ ∈ qs →
      (qs.map fun q => relrk (G.liveY hm ω ∩ q.1) (G.liveZ hm ω ∩ q.1) ((G.toVarRestr hm ω).apply q.2)).prod ≤
        relrk (G.liveY hm ω ∩ q₀.1) (G.liveZ hm ω ∩ q₀.1) ((G.toVarRestr hm ω).apply q₀.2) := by
    intro qs; induction qs with
    | nil => intro _ h; cases h
    | cons a tl ih =>
        intro q₀ hq₀
        simp only [List.map_cons, List.prod_cons]
        have htl_le1 : (tl.map fun q => relrk (G.liveY hm ω ∩ q.1) (G.liveZ hm ω ∩ q.1)
            ((G.toVarRestr hm ω).apply q.2)).prod ≤ 1 := by
          clear ih hq₀ a
          induction tl with
          | nil => simp
          | cons b tl' ih' =>
              simp only [List.map_cons, List.prod_cons]
              have hnn : 0 ≤ (tl'.map fun q => relrk (G.liveY hm ω ∩ q.1) (G.liveZ hm ω ∩ q.1)
                  ((G.toVarRestr hm ω).apply q.2)).prod :=
                List.prod_nonneg fun x hx => by
                  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx; exact relrk_nonneg _ _ _
              calc _ ≤ 1 * 1 := mul_le_mul (relrk_le_one _ _ _) ih' hnn zero_le_one
                _ = 1 := one_mul 1
        rcases List.mem_cons.mp hq₀ with rfl | hmem
        · calc _ ≤ relrk (G.liveY hm ω ∩ q₀.1) (G.liveZ hm ω ∩ q₀.1) ((G.toVarRestr hm ω).apply q₀.2) * 1 :=
                mul_le_mul_of_nonneg_left htl_le1 (relrk_nonneg _ _ _)
            _ = _ := mul_one _
        · have hnn : 0 ≤ (tl.map fun q => relrk (G.liveY hm ω ∩ q.1) (G.liveZ hm ω ∩ q.1)
              ((G.toVarRestr hm ω).apply q.2)).prod :=
            List.prod_nonneg fun x hx => by
              obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx; exact relrk_nonneg _ _ _
          calc _ ≤ 1 * (tl.map fun q => relrk (G.liveY hm ω ∩ q.1) (G.liveZ hm ω ∩ q.1)
                ((G.toVarRestr hm ω).apply q.2)).prod :=
                mul_le_mul_of_nonneg_right (relrk_le_one _ _ _) hnn
            _ = _ := one_mul _
            _ ≤ _ := ih q₀ hmem
  exact hprod_le_mem ps (p₀.2, Φ₀.eval) hmem_ps

/-!
## Section 2. Inductive Step Cases 2 & 3 (`CELS '18` §5.2.2–§5.2.3 & Claim 22)
-/

/-- Exact partition of `G.activeSet j ∩ V` across the `m` sub-segments of half `b` of segment `j`. -/
private theorem seg_half_subseg_sum {m d M n : Nat} (hm : 1 ≤ m)
    (G : SegFamily m (d + 1) M n) (V : Finset (Fin n)) (j : Fin M) (b : Fin 2) :
    ∑ ℓ : Fin m,
      (Finset.univ.filter fun u : Fin (2 * celsNumVars m d) =>
        G.emb j (segHalfEmb m (d + 1) b (celsTopSegEmb m d ℓ u)) ∈ G.activeSet j ∩ V).card =
      (Finset.univ.filter fun x : Fin (celsNumVars m (d + 1)) =>
        G.emb j (segHalfEmb m (d + 1) b x) ∈ G.activeSet j ∩ V).card := by
  let f : Fin m → Fin (2 * celsNumVars m d) → Fin (celsNumVars m (d + 1)) :=
    fun ℓ u => celsTopSegEmb m d ℓ u
  have hbi : (Finset.univ.filter fun x : Fin (celsNumVars m (d + 1)) =>
      G.emb j (segHalfEmb m (d + 1) b x) ∈ G.activeSet j ∩ V) =
      Finset.univ.biUnion fun ℓ : Fin m =>
        (Finset.univ.filter fun u : Fin (2 * celsNumVars m d) =>
          G.emb j (segHalfEmb m (d + 1) b (celsTopSegEmb m d ℓ u)) ∈ G.activeSet j ∩ V).image
          (celsTopSegEmb m d ℓ) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · intro hx
      have hnd : 0 < 2 * celsNumVars m d := by have := celsNumVars_pos hm d; omega
      have hxlt : x.val < m * (2 * celsNumVars m d) := by
        have h1 : x.val < 2 * m * celsNumVars m d := (celsNumVars_succ m d) ▸ x.isLt
        linarith
      let ℓ : Fin m := ⟨x.val / (2 * celsNumVars m d), Nat.div_lt_of_lt_mul (by linarith)⟩
      let u : Fin (2 * celsNumVars m d) := ⟨x.val % (2 * celsNumVars m d), Nat.mod_lt _ hnd⟩
      have heq : celsTopSegEmb m d ℓ u = x := by
        apply Fin.ext
        change (x.val / (2 * celsNumVars m d)) * (2 * celsNumVars m d) +
          x.val % (2 * celsNumVars m d) = x.val
        have := Nat.div_add_mod x.val (2 * celsNumVars m d); linarith
      exact ⟨ℓ, u, heq ▸ hx, heq⟩
    · rintro ⟨ℓ, u, hu, rfl⟩; exact hu
  rw [hbi, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun ℓ _ => ?_
    exact (Finset.card_image_of_injective _ (celsTopSegEmb m d ℓ).injective).symm
  · intro ℓ₁ _ ℓ₂ _ hne
    exact (celsTopSegEmb_disjoint hne).mono
      (Finset.image_subset_image (Finset.subset_univ _))
      (Finset.image_subset_image (Finset.subset_univ _))

/-- Averaging lemma (`CELS '18` Claim 22): given `m` nonnegative reals `p ℓ ≤ 1` with sum
`≥ α * m`, at least `(α / 2) * m` indices satisfy `p ℓ ≥ α / 2`. -/
private theorem cels_averaging_half {m : Nat} (p : Fin m → ℝ)
    (hp1 : ∀ ℓ, p ℓ ≤ 1) {α : ℝ} (hα : 0 ≤ α) (hsum : α * (m : ℝ) ≤ ∑ ℓ : Fin m, p ℓ) :
    (α / 2) * (m : ℝ) ≤ ((Finset.univ.filter fun ℓ : Fin m => α / 2 ≤ p ℓ).card : ℝ) := by
  let L := Finset.univ.filter fun ℓ : Fin m => α / 2 ≤ p ℓ
  have hsplit : ∑ ℓ : Fin m, p ℓ = (∑ ℓ ∈ L, p ℓ) + ∑ ℓ ∈ Finset.univ \ L, p ℓ := by
    rw [← Finset.sum_sdiff (Finset.subset_univ L)]; ring
  have h1 : ∑ ℓ ∈ L, p ℓ ≤ (L.card : ℝ) := by
    calc ∑ ℓ ∈ L, p ℓ ≤ ∑ _ℓ ∈ L, (1 : ℝ) := Finset.sum_le_sum fun ℓ _ => hp1 ℓ
      _ = (L.card : ℝ) := by simp
  have h2 : ∑ ℓ ∈ Finset.univ \ L, p ℓ ≤ (m : ℝ) * (α / 2) := by
    have hlt : ∀ ℓ ∈ Finset.univ \ L, p ℓ ≤ α / 2 := fun ℓ hℓ => by
      have hn : ℓ ∉ L := (Finset.mem_sdiff.mp hℓ).2
      by_contra hgt; push Not at hgt; exact hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt hgt⟩)
    calc ∑ ℓ ∈ Finset.univ \ L, p ℓ
        ≤ ∑ _ℓ ∈ Finset.univ \ L, (α / 2) := Finset.sum_le_sum hlt
      _ = ((Finset.univ \ L).card : ℝ) * (α / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (m : ℝ) * (α / 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          have : (Finset.univ \ L).card ≤ m := by
            have := Finset.card_le_univ (Finset.univ \ L); simpa [Fintype.card_fin] using this
          exact_mod_cast this
  linarith

/-- **Case 2 of `CELS '18` Theorem 16 (Heavy-Segment Half Selection & Claim 22):**
if at least `M / 4` segments contain a `(1/4)`-heavy factor `p ∈ fs`, then with probability
`≥ 1 - (2/3)^{M/4} ≥ 1 - exp(-P.q)` some such segment selects its dense half, where Claim 22
yields `m / 8 ≥ m / 10` sub-segments of density `≥ 1 / 8`, reducing to the depth-`d` inductive
hypothesis with failure probability `≤ E_d + exp(-P.q)`. -/
theorem cels_thm16_case2 {n d M S : Nat} {F : Type} [Field F]
    (P : CELSParams) {E_d : ℝ} (hEd_nn : 0 ≤ E_d) (hM : P.m ≤ 10 * M)
    (G : SegFamily P.m (d + 1) M n)
    (c : F) (fs : List (List (RawProdML F n d) × Finset (Fin n)))
    (ht : RawProdML.IsValid (d := d + 1) (c, fs))
    (hfan : RawProdML.InternalSumFanInLe S (d := d + 1) (c, fs))
    (hcase2 : (M : ℝ) / 4 ≤ ((Finset.univ.filter fun j : Fin M =>
      ∃ p ∈ fs, ((2 * celsNumVars P.m (d + 1) : Nat) : ℝ) / 4 <
        ((G.activeSet j ∩ p.2).card : ℝ)).card : ℝ))
    (hIH : ∀ (M' : Nat) (ε' : ℝ), P.m ≤ 10 * M' → 0 < ε' → ε' ≤ 1 → 1 ≤ ε' ^ 4 * (M' : ℝ) →
      ∀ (G' : SegFamily P.m d M' n),
        (∀ k : Fin M', ε' * ((2 * celsNumVars P.m d : Nat) : ℝ) ≤ ((G'.activeLocal k).card : ℝ)) →
        ∀ (Φ₀ : SumMLTree F n d), Φ₀.terms.length ≤ S → Φ₀.InternalSumFanInLe S →
          (multiSegProbSpace P.hm_pos d M').probOfEvent
            (fun ω' => E_d ≤ relrk (G'.liveY P.hm_pos ω') (G'.liveZ P.hm_pos ω')
              ((G'.toVarRestr P.hm_pos ω').apply Φ₀.eval)) ≤ E_d) :
    (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent
      (fun ω => E_d ≤ relrk (G.liveY P.hm_pos ω) (G.liveZ P.hm_pos ω)
        ((G.toVarRestr P.hm_pos ω).apply (RawProdML.eval (d := d + 1) (c, fs)))) ≤
      E_d + Real.exp (-P.q) := by
  classical
  let H := celsNumVars P.m (d + 1)
  let h0 := celsNumVars P.m d
  have hH_pos : 0 < H := celsNumVars_pos P.hm_pos (d + 1)
  have hh0_pos : 0 < h0 := celsNumVars_pos P.hm_pos d
  let M_unshat : Finset (Fin M) := Finset.univ.filter fun j =>
    ∃ p ∈ fs, ((2 * H : Nat) : ℝ) / 4 < ((G.activeSet j ∩ p.2).card : ℝ)
  -- For each `j ∈ M_unshat`, choose a `(1/4)`-heavy factor `pOf j ∈ fs` and dense half `b j : Fin 2`
  have hex_hb : ∀ j : Fin M, j ∈ M_unshat →
      ∃ p ∈ fs, ∃ b₀ : Fin 2,
        (H : ℝ) / 4 ≤ ((Finset.univ.filter fun x : Fin H =>
          G.emb j (segHalfEmb P.m (d + 1) b₀ x) ∈ G.activeSet j ∩ p.2).card : ℝ) := by
    intro j hj
    obtain ⟨p, hp, hgt⟩ := (Finset.mem_filter.mp hj).2
    have hsum : (Finset.univ.filter fun x : Fin H => G.emb j (segHalfEmb P.m (d + 1) 0 x) ∈ G.activeSet j ∩ p.2).card +
        (Finset.univ.filter fun x : Fin H => G.emb j (segHalfEmb P.m (d + 1) 1 x) ∈ G.activeSet j ∩ p.2).card =
        (G.activeSet j ∩ p.2).card := by
      have hbi : G.activeSet j ∩ p.2 =
          (Finset.univ.filter fun x : Fin H => G.emb j (segHalfEmb P.m (d + 1) 0 x) ∈ G.activeSet j ∩ p.2).image
            (fun x => G.emb j (segHalfEmb P.m (d + 1) 0 x)) ∪
          (Finset.univ.filter fun x : Fin H => G.emb j (segHalfEmb P.m (d + 1) 1 x) ∈ G.activeSet j ∩ p.2).image
            (fun x => G.emb j (segHalfEmb P.m (d + 1) 1 x)) := by
        ext v; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hv
          obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hv).1
          obtain ⟨b₀, x, rfl⟩ := segHalfEmb_cover P.hm_pos (d + 1) u
          fin_cases b₀
          · left; exact ⟨x, hv, rfl⟩
          · right; exact ⟨x, hv, rfl⟩
        · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) <;> exact hx
      have hdisj : Disjoint
          ((Finset.univ.filter fun x : Fin H => G.emb j (segHalfEmb P.m (d + 1) 0 x) ∈ G.activeSet j ∩ p.2).image
            (fun x => G.emb j (segHalfEmb P.m (d + 1) 0 x)))
          ((Finset.univ.filter fun x : Fin H => G.emb j (segHalfEmb P.m (d + 1) 1 x) ∈ G.activeSet j ∩ p.2).image
            (fun x => G.emb j (segHalfEmb P.m (d + 1) 1 x))) := by
        rw [Finset.disjoint_left]; intro v h1 h2
        obtain ⟨x₀, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨x₁, _, heq⟩ := Finset.mem_image.mp h2
        exact Finset.disjoint_left.mp (segHalfEmb_disjoint (m := P.m) (d := d + 1) (by decide : (0 : Fin 2) ≠ 1))
          (Finset.mem_image.mpr ⟨x₀, Finset.mem_univ _, rfl⟩)
          (Finset.mem_image.mpr ⟨x₁, Finset.mem_univ _, (G.emb j).injective heq⟩)
      conv_rhs => rw [hbi]
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun _ _ h => (segHalfEmb P.m (d + 1) 0).injective ((G.emb j).injective h)),
        Finset.card_image_of_injective _ (fun _ _ h => (segHalfEmb P.m (d + 1) 1).injective ((G.emb j).injective h))]
    have hsum_r : ((Finset.univ.filter fun x : Fin H =>
        G.emb j (segHalfEmb P.m (d + 1) 0 x) ∈ G.activeSet j ∩ p.2).card : ℝ) +
        ((Finset.univ.filter fun x : Fin H => G.emb j (segHalfEmb P.m (d + 1) 1 x) ∈ G.activeSet j ∩ p.2).card : ℝ) =
        ((G.activeSet j ∩ p.2).card : ℝ) := by exact_mod_cast hsum
    have h2H : ((2 * H : Nat) : ℝ) = 2 * (H : ℝ) := by push_cast; ring
    rw [h2H] at hgt
    by_cases h0ge : (H : ℝ) / 4 ≤ ((Finset.univ.filter fun x : Fin H =>
        G.emb j (segHalfEmb P.m (d + 1) 0 x) ∈ G.activeSet j ∩ p.2).card : ℝ)
    · exact ⟨p, hp, 0, h0ge⟩
    · exact ⟨p, hp, 1, by linarith⟩
  let b : Fin M → Fin 2 := fun j =>
    if hj : j ∈ M_unshat then Classical.choose (Classical.choose_spec (hex_hb j hj)).2 else 0
  let Ev : (Fin M → SegSample P.m (d + 1)) → Prop := fun ω =>
    E_d ≤ relrk (G.liveY P.hm_pos ω) (G.liveZ P.hm_pos ω)
      ((G.toVarRestr P.hm_pos ω).apply (RawProdML.eval (d := d + 1) (c, fs)))
  let E_miss : (Fin M → SegSample P.m (d + 1)) → Prop := fun ω =>
    ∀ j ∈ M_unshat, segInHalf (b j) (ω j) = false
  have hsplit : (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent Ev ≤
      (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent
        (fun ω => (∃ j ∈ M_unshat, segInHalf (b j) (ω j) = true) ∧ Ev ω) +
      (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent E_miss := by
    have hor := (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent_or_le
      (fun ω => (∃ j ∈ M_unshat, segInHalf (b j) (ω j) = true) ∧ Ev ω) E_miss
    refine le_trans ((multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent_mono fun ω hEv => ?_) hor
    by_cases hex : ∃ j ∈ M_unshat, segInHalf (b j) (ω j) = true
    · exact Or.inl ⟨hex, hEv⟩
    · refine Or.inr fun j hj => ?_
      cases h : segInHalf (b j) (ω j)
      · rfl
      · exact False.elim (hex ⟨j, hj, h⟩)
  -- Bound 1: Pr[E_miss] = (2/3)^{|M_unshat|} ≤ exp(-P.q)
  have hmiss_le : (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent E_miss ≤ Real.exp (-P.q) := by
    have hprod : (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent E_miss =
        ∏ j : Fin M, (segProbSpace P.hm_pos (d + 1)).probOfEvent
          (fun s => j ∈ M_unshat → segInHalf (b j) s = false) := by
      unfold FinProbSpace.probOfEvent multiSegProbSpace
      simp_rw [Finset.sum_filter]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      change (if E_miss ω then ∏ j : Fin M, (segProbSpace P.hm_pos (d + 1)).prob (ω j) else 0) =
        ∏ j : Fin M, if j ∈ M_unshat → segInHalf (b j) (ω j) = false then
          (segProbSpace P.hm_pos (d + 1)).prob (ω j) else 0
      by_cases hE : E_miss ω
      · simp only [hE, ↓reduceIte]
        exact Finset.prod_congr rfl fun j _ => by
          split_ifs with h
          · rfl
          · exact absurd (hE j) h
      · simp only [hE, ↓reduceIte]
        have hnot : ∃ j : Fin M, ¬ (j ∈ M_unshat → segInHalf (b j) (ω j) = false) := by
          by_contra hall; push Not at hall; exact hE hall
        obtain ⟨j₀, hj₀⟩ := hnot
        exact (Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp only [hj₀, ↓reduceIte])).symm
    have hterm : ∀ j : Fin M,
        (segProbSpace P.hm_pos (d + 1)).probOfEvent (fun s => j ∈ M_unshat → segInHalf (b j) s = false) =
          if j ∈ M_unshat then (2 / 3 : ℝ) else 1 := by
      intro j
      by_cases hj : j ∈ M_unshat
      · simp only [hj, true_implies, ↓reduceIte]
        have hcomp : (segProbSpace P.hm_pos (d + 1)).probOfEvent (fun s => segInHalf (b j) s = false) +
            (segProbSpace P.hm_pos (d + 1)).probOfEvent (fun s => segInHalf (b j) s = true) = 1 := by
          unfold FinProbSpace.probOfEvent
          rw [← Finset.sum_union]
          · have hu : (Finset.univ.filter fun s : SegSample P.m (d + 1) => segInHalf (b j) s = false) ∪
                (Finset.univ.filter fun s : SegSample P.m (d + 1) => segInHalf (b j) s = true) = Finset.univ := by
              ext s; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
              cases segInHalf (b j) s <;> simp
            rw [hu]; exact (segProbSpace P.hm_pos (d + 1)).sum_one
          · rw [Finset.disjoint_left]; intro s h1 h2
            have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; simp_all
        linarith [segProbSpace_inHalf P.hm_pos (d + 1) (b j)]
      · simp only [hj, false_implies, ↓reduceIte]
        unfold FinProbSpace.probOfEvent; simp [(segProbSpace P.hm_pos (d + 1)).sum_one]
    rw [hprod]
    simp_rw [hterm]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
    have h23_exp : (2 / 3 : ℝ) ≤ Real.exp (-(1 / 3 : ℝ)) := by
      have := Real.add_one_le_exp (-(1 / 3 : ℝ)); linarith
    calc (2 / 3 : ℝ) ^ M_unshat.card
        ≤ (Real.exp (-(1 / 3 : ℝ))) ^ M_unshat.card := pow_le_pow_left₀ (by norm_num) h23_exp _
      _ = Real.exp (-(M_unshat.card : ℝ) / 3) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-P.q) := by
          apply Real.exp_le_exp.mpr
          have hM_huge : (1000 : ℝ) * P.q ≤ (M : ℝ) := by
            have hk_ge := P.hk_ge; have hq_k := P.hq_le_k
            have hnat : 10000 * P.k ≤ P.m :=
              le_trans (by nlinarith : 10000 * P.k ≤ P.k ^ 2)
                (le_trans (Nat.pow_le_pow_right (by omega) (by omega)) P.hm_ge)
            have hreal : (10000 : ℝ) * (P.k : ℝ) ≤ 10 * (M : ℝ) := by exact_mod_cast le_trans hnat hM
            linarith
          linarith
  -- Bound 2: Disjoint first-hit decomposition over `j₀ ∈ M_unshat`, then `multiSeg_cond_subsegs` + `hIH`
  let FirstHit : Fin M → (Fin M → SegSample P.m (d + 1)) → Prop := fun j₀ ω =>
    (∀ j ∈ M_unshat, j < j₀ → segInHalf (b j) (ω j) = false) ∧ segInHalf (b j₀) (ω j₀) = true
  have hdisj_first : (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent
      (fun ω => (∃ j ∈ M_unshat, segInHalf (b j) (ω j) = true) ∧ Ev ω) =
      ∑ j₀ ∈ M_unshat, (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent
        (fun ω => FirstHit j₀ ω ∧ Ev ω) := by
    unfold FinProbSpace.probOfEvent
    have hbi : (Finset.univ.filter fun ω => (∃ j ∈ M_unshat, segInHalf (b j) (ω j) = true) ∧ Ev ω) =
        M_unshat.biUnion fun j₀ => Finset.univ.filter fun ω => FirstHit j₀ ω ∧ Ev ω := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, FirstHit]
      constructor
      · rintro ⟨⟨j, hj, htrue⟩, hEv⟩
        let Hset := M_unshat.filter fun j' => segInHalf (b j') (ω j') = true
        have hne : Hset.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨hj, htrue⟩⟩
        let j₀ := Hset.min' hne
        have hj₀_mem := Finset.mem_filter.mp (Hset.min'_mem hne)
        refine ⟨j₀, hj₀_mem.1, ⟨fun j' hj' hlt => ?_, hj₀_mem.2⟩, hEv⟩
        cases h : segInHalf (b j') (ω j')
        · rfl
        · exfalso
          have hle := Hset.min'_le j' (Finset.mem_filter.mpr ⟨hj', h⟩)
          exact not_le_of_gt hlt hle
      · rintro ⟨j₀, hj₀, ⟨_, htrue⟩, hEv⟩
        exact ⟨⟨j₀, hj₀, htrue⟩, hEv⟩
    rw [hbi, Finset.sum_biUnion]
    intro j₁ hj₁ j₂ hj₂ hne
    change Disjoint _ _; rw [Finset.disjoint_left]; intro ω h1 h2
    have hf1 := (Finset.mem_filter.mp h1).2.1
    have hf2 := (Finset.mem_filter.mp h2).2.1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hf2.1 j₁ hj₁ hlt; rw [hf1.2] at this; cases this
    · have := hf1.1 j₂ hj₂ hgt; rw [hf2.2] at this; cases this
  have hslice : ∀ j₀ ∈ M_unshat,
      (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent (fun ω => FirstHit j₀ ω ∧ Ev ω) ≤
        E_d * (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent (fun ω => FirstHit j₀ ω) := by
    intro j₀ hj₀
    set p₀ := Classical.choose (hex_hb j₀ hj₀)
    have hp₀_spec := Classical.choose_spec (hex_hb j₀ hj₀)
    have hp₀_mem : p₀ ∈ fs := hp₀_spec.1
    have hb₀_spec : (H : ℝ) / 4 ≤ ((Finset.univ.filter fun x : Fin H =>
        G.emb j₀ (segHalfEmb P.m (d + 1) (b j₀) x) ∈ G.activeSet j₀ ∩ p₀.2).card : ℝ) := by
      have hspec := Classical.choose_spec hp₀_spec.2
      simpa only [b, hj₀, ↓reduceDIte] using hspec
    -- Apply Claim 22 (`cels_averaging_half`) across the `m` sub-segments of half `b j₀` of segment `j₀`
    let dens : Fin P.m → ℝ := fun ℓ =>
      ((Finset.univ.filter fun u : Fin (2 * h0) =>
        G.emb j₀ (segHalfEmb P.m (d + 1) (b j₀) (celsTopSegEmb P.m d ℓ u)) ∈ G.activeSet j₀ ∩ p₀.2).card : ℝ) /
        ((2 * h0 : Nat) : ℝ)
    have h2h0_pos : (0 : ℝ) < ((2 * h0 : Nat) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdens_le1 : ∀ ℓ, dens ℓ ≤ 1 := fun ℓ => by
      rw [div_le_one h2h0_pos]
      have hle : (Finset.univ.filter fun u : Fin (2 * h0) =>
          G.emb j₀ (segHalfEmb P.m (d + 1) (b j₀) (celsTopSegEmb P.m d ℓ u)) ∈
            G.activeSet j₀ ∩ p₀.2).card ≤ 2 * h0 := by
        simpa [Fintype.card_fin] using Finset.card_le_univ (Finset.univ.filter fun u : Fin (2 * h0) =>
          G.emb j₀ (segHalfEmb P.m (d + 1) (b j₀) (celsTopSegEmb P.m d ℓ u)) ∈ G.activeSet j₀ ∩ p₀.2)
      exact_mod_cast hle
    have hdens_sum : (1 / 4 : ℝ) * (P.m : ℝ) ≤ ∑ ℓ : Fin P.m, dens ℓ := by
      rw [← Finset.sum_div, le_div_iff₀ h2h0_pos]
      have hsum_eq : (∑ ℓ : Fin P.m,
          ((Finset.univ.filter fun u : Fin (2 * h0) =>
            G.emb j₀ (segHalfEmb P.m (d + 1) (b j₀) (celsTopSegEmb P.m d ℓ u)) ∈ G.activeSet j₀ ∩ p₀.2).card : ℝ)) =
          ((Finset.univ.filter fun x : Fin H =>
            G.emb j₀ (segHalfEmb P.m (d + 1) (b j₀) x) ∈ G.activeSet j₀ ∩ p₀.2).card : ℝ) := by
        exact_mod_cast seg_half_subseg_sum P.hm_pos G p₀.2 j₀ (b j₀)
      rw [hsum_eq]
      have hH_eq : (H : ℝ) = (P.m : ℝ) * ((2 * h0 : Nat) : ℝ) := by
        have hnat : H = P.m * (2 * h0) := by
          dsimp only [H, h0]; rw [celsNumVars_succ]; ring
        exact_mod_cast hnat
      rw [hH_eq] at hb₀_spec; linarith
    let GoodL : Finset (Fin P.m) := Finset.univ.filter fun ℓ : Fin P.m => (1 / 8 : ℝ) ≤ dens ℓ
    have hGoodL_card : (P.m : ℝ) / 8 ≤ (GoodL.card : ℝ) := by
      have := cels_averaging_half dens hdens_le1 (by norm_num) hdens_sum
      have h18 : (1 / 4 : ℝ) / 2 = 1 / 8 := by norm_num
      rw [h18] at this; linarith
    have hM'_ge : P.m ≤ 10 * GoodL.card := by
      have : (P.m : ℝ) ≤ 10 * (GoodL.card : ℝ) := by linarith
      exact_mod_cast this
    have hεM' : 1 ≤ (1 / 8 : ℝ) ^ 4 * (GoodL.card : ℝ) := by
      have hk_ge := P.hk_ge
      have hm_big : 40960 ≤ P.m := by
        have h1 : 40960 ≤ P.k := by omega
        exact le_trans h1 (le_trans (Nat.le_self_pow (by omega) P.k) P.hm_ge)
      have hmr : (40960 : ℝ) ≤ (P.m : ℝ) := by exact_mod_cast hm_big
      linarith
    let eL : Fin GoodL.card ≃ {ℓ : Fin P.m // ℓ ∈ GoodL} :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe GoodL)).symm
    let E : Fin GoodL.card ↪ (Fin M × Fin P.m) :=
      ⟨fun k => (j₀, (eL k).1), fun k₁ k₂ h => eL.injective (Subtype.ext (congrArg Prod.snd h))⟩
    let P_out : (Fin M → SegSample P.m (d + 1)) → Prop := fun ω =>
      ∀ j ∈ M_unshat, j < j₀ → segInHalf (b j) (ω j) = false
    have hP_inv : ∀ ω_out ω', (∀ j ∈ ({j₀} : Finset (Fin M)), segInHalf (b j) (ω_out j) = true) →
        (P_out (patchSubsegs P.hm_pos E b ω_out ω') ↔ P_out ω_out) := by
      intro ω_out ω' _
      have hsame : ∀ j : Fin M, j < j₀ → patchSubsegs P.hm_pos E b ω_out ω' j = ω_out j := by
        intro j hlt
        have hne : j ≠ j₀ := ne_of_lt hlt
        unfold patchSubsegs
        by_cases hinh : segInHalf (b j) (ω_out j) = true
        · simp only [hinh, ↓reduceIte]
          have hnex : ∀ ℓ, ¬ ∃ k : Fin GoodL.card, E k = (j, ℓ) := by
            rintro ℓ ⟨k, hk⟩; exact hne (congrArg Prod.fst hk).symm
          let defS : Fin P.m → SegSample P.m d :=
            fun _ => .inr (.inr (⟨0, celsNumVars_pos P.hm_pos d⟩, ⟨0, celsNumVars_pos P.hm_pos d⟩))
          have hfun : (fun ℓ => if h : ∃ k : Fin GoodL.card, E k = (j, ℓ) then ω' (Classical.choose h)
              else segUnpackSub (ω_out j) defS ℓ) = segUnpackSub (ω_out j) defS := by
            funext ℓ; simp only [hnex ℓ, ↓reduceDIte]
          rw [hfun, segPackSub_unpack hinh]
        · simp only [hinh, Bool.false_eq_true, ↓reduceIte]
      constructor <;> intro h j hj hlt
      · rw [← hsame j hlt]; exact h j hj hlt
      · rw [hsame j hlt]; exact h j hj hlt
    have hsub := multiSeg_cond_subsegs P.hm_pos {j₀} b E (fun _ => Finset.mem_singleton_self j₀)
      P_out Ev hP_inv hEd_nn ?_
    · have hEq1 : (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent (fun ω => FirstHit j₀ ω ∧ Ev ω) =
          (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent
            (fun ω => P_out ω ∧ (∀ j ∈ ({j₀} : Finset (Fin M)), segInHalf (b j) (ω j) = true) ∧ Ev ω) := by
        unfold FinProbSpace.probOfEvent; congr 1; ext ω; simp [FirstHit, P_out, and_assoc]
      have hEq2 : (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent (fun ω => FirstHit j₀ ω) =
          (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent
            (fun ω => P_out ω ∧ ∀ j ∈ ({j₀} : Finset (Fin M)), segInHalf (b j) (ω j) = true) := by
        unfold FinProbSpace.probOfEvent; congr 1; ext ω; simp [FirstHit, P_out]
      rw [hEq1, hEq2]; exact hsub
    · intro ω_out _ hact_out
      have hact_E : ∀ k : Fin GoodL.card, segInHalf (b (E k).1) (ω_out (E k).1) = true :=
        fun k => hact_out j₀ (Finset.mem_singleton_self j₀)
      let G' := subSegFamily P.hm_pos G p₀.2 b E ω_out
      let r_out : Fin n → Option F := subConstRestr P.hm_pos G p₀.2 b E ω_out
      let Φ₀ : SumMLTree F n d := ⟨p₀.1, fun t ht' => ((ht.2 p₀ hp₀_mem).2 t ht').1⟩
      let Φ₀' := applyConstRestrTree r_out Φ₀
      have hG'_dens : ∀ k : Fin GoodL.card,
          (1 / 8 : ℝ) * ((2 * celsNumVars P.m d : Nat) : ℝ) ≤ ((G'.activeLocal k).card : ℝ) := by
        intro k
        have hmem : (1 / 8 : ℝ) ≤ dens (eL k).1 := (Finset.mem_filter.mp (eL k).2).2
        have hmul := (le_div_iff₀ h2h0_pos).mp hmem
        exact hmul
      have hΦ₀'_len : Φ₀'.terms.length ≤ S := by
        rw [applyConstRestrTree_length]; exact (hfan p₀ hp₀_mem).1
      have hΦ₀'_fan : Φ₀'.InternalSumFanInLe S :=
        applyConstRestrTree_internalSumFanInLe r_out (hfan p₀ hp₀_mem).2
      refine le_trans ((multiSegProbSpace P.hm_pos d GoodL.card).probOfEvent_mono fun ω' hEv => ?_)
        (hIH GoodL.card (1 / 8) hM'_ge (by norm_num) (by norm_num) hεM' G' hG'_dens Φ₀' hΦ₀'_len hΦ₀'_fan)
      exact le_trans hEv (subSeg_relrk_term_le P.hm_pos G c fs ht p₀ hp₀_mem b E ω_out hact_E ω')
  have hmain_le : (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent
      (fun ω => (∃ j ∈ M_unshat, segInHalf (b j) (ω j) = true) ∧ Ev ω) ≤ E_d := by
    rw [hdisj_first]
    calc ∑ j₀ ∈ M_unshat, (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent (fun ω => FirstHit j₀ ω ∧ Ev ω)
        ≤ ∑ j₀ ∈ M_unshat, E_d * (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent (fun ω => FirstHit j₀ ω) :=
          Finset.sum_le_sum hslice
      _ = E_d * ∑ j₀ ∈ M_unshat, (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent (fun ω => FirstHit j₀ ω) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ E_d * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ hEd_nn
          have hsum_eq : ∑ j₀ ∈ M_unshat, (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent (fun ω => FirstHit j₀ ω) =
              (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent (fun ω => ∃ j₀ ∈ M_unshat, FirstHit j₀ ω) := by
            unfold FinProbSpace.probOfEvent
            have hbi : (Finset.univ.filter fun ω => ∃ j₀ ∈ M_unshat, FirstHit j₀ ω) =
                M_unshat.biUnion fun j₀ => Finset.univ.filter fun ω => FirstHit j₀ ω := by
              ext ω; simp
            rw [hbi, Finset.sum_biUnion]
            intro j₁ hj₁ j₂ hj₂ hne
            change Disjoint _ _; rw [Finset.disjoint_left]; intro ω h1 h2
            have hf1 := (Finset.mem_filter.mp h1).2
            have hf2 := (Finset.mem_filter.mp h2).2
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have := hf2.1 j₁ hj₁ hlt; rw [hf1.2] at this; cases this
            · have := hf1.1 j₂ hj₂ hgt; rw [hf2.2] at this; cases this
          rw [hsum_eq]
          exact (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent_le_one _
      _ = E_d := mul_one E_d
  linarith

/-- **Exact Divisor Verification for `CELS '18` Case 3b (`cels_case3b_M_prime_ge`):**
when `M ≥ m² / (16 * k⁴)` and `M' = M / (16 * k)` (with `k ≥ 10⁶` and `k²⁰ ≤ m`), the exact
divisor is `16 * k * (16 * k⁴) = 256 * k⁵` (guarding against the `128 * k⁵` misprint in
`arXiv:1804.02520` §5.2.3), which still satisfies `M' ≥ m² / (256 * k⁵) - 1 ≥ m / 10`. -/
theorem cels_case3b_M_prime_ge (P : CELSParams) {M : Nat}
    (hM_lb : (P.m : ℝ) ^ 2 / (16 * (P.k : ℝ) ^ 4) ≤ (M : ℝ)) :
    let M' := M / (16 * P.k)
    (P.m : ℝ) ^ 2 / (256 * (P.k : ℝ) ^ 5) - 1 ≤ (M' : ℝ) ∧ P.m ≤ 10 * M' := by
  intro M'
  have hk_ge := P.hk_ge
  have hk_pos : (0 : ℝ) < (P.k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiv_ge : (M : ℝ) / (16 * (P.k : ℝ)) - 1 ≤ (M' : ℝ) := by
    have hnat : M < (M' + 1) * (16 * P.k) := by
      have h1 : 16 * P.k * M' + M % (16 * P.k) = M := Nat.div_add_mod M (16 * P.k)
      have h2 := Nat.mod_lt M (show 0 < 16 * P.k by omega)
      have h3 : (M' + 1) * (16 * P.k) = 16 * P.k * M' + 16 * P.k := by ring
      omega
    have hreal : (M : ℝ) < ((M' : ℝ) + 1) * (16 * (P.k : ℝ)) := by exact_mod_cast hnat
    rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    linarith
  have h1 : (P.m : ℝ) ^ 2 / (256 * (P.k : ℝ) ^ 5) - 1 ≤ (M' : ℝ) := by
    have hq : (P.m : ℝ) ^ 2 / (256 * (P.k : ℝ) ^ 5) ≤ (M : ℝ) / (16 * (P.k : ℝ)) := by
      have heq : (P.m : ℝ) ^ 2 / (256 * (P.k : ℝ) ^ 5) =
          ((P.m : ℝ) ^ 2 / (16 * (P.k : ℝ) ^ 4)) / (16 * (P.k : ℝ)) := by
        field_simp [ne_of_gt hk_pos]; ring
      rw [heq]
      exact div_le_div_of_nonneg_right hM_lb (by positivity)
    linarith
  have h2 : P.m ≤ 10 * M' := by
    have h512 : 512 * P.k ^ 5 ≤ P.m := by
      have hk15 : 512 ≤ P.k ^ 15 := le_trans (by omega : 512 ≤ P.k) (Nat.le_self_pow (by omega) P.k)
      calc 512 * P.k ^ 5 ≤ P.k ^ 15 * P.k ^ 5 := Nat.mul_le_mul_right _ hk15
        _ = P.k ^ 20 := by ring
        _ ≤ P.m := P.hm_ge
    have h512_r : 512 * (P.k : ℝ) ^ 5 ≤ (P.m : ℝ) := by exact_mod_cast h512
    have hm_pos : (0 : ℝ) < (P.m : ℝ) := Nat.cast_pos.mpr P.hm_pos
    have hm2_ge : 2 * (P.m : ℝ) ≤ (P.m : ℝ) ^ 2 / (256 * (P.k : ℝ) ^ 5) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hm_ge2 : (2 : ℝ) ≤ (P.m : ℝ) := by
      have hk5 : 1 ≤ P.k ^ 5 := one_le_pow₀ (by omega)
      have : 2 ≤ P.m := le_trans (by omega : 2 ≤ 512 * P.k ^ 5) h512
      exact_mod_cast this
    have hreal : (P.m : ℝ) ≤ 10 * (M' : ℝ) := by linarith
    exact_mod_cast hreal
  exact ⟨h1, h2⟩

/-- Pure combinatorial sub-segment extraction for `CELS '18` Cases 3a and 3b: given a subset `J`
of at least `M / (6 * k)` segments where each segment's chosen half has average sub-segment
density `≥ α = ε / (2 * k)` (and every sub-segment has density `≤ 1`), extracts `(M', ε', E)`
landing in `J × Fin P.m` with `P.m ≤ 10 * M'`, `0 < ε' ≤ 1`, `1 ≤ ε' ^ 4 * M'`, and
`∀ k, ε' ≤ dens (E k).1 (E k).2`. -/
private theorem cels_case3_extract_subsegs {M : Nat} (P : CELSParams)
    {ε : ℝ} (hM : P.m ≤ 10 * M) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hεM : 1 ≤ ε ^ 4 * (M : ℝ))
    (J : Finset (Fin M)) (hJcard : (M : ℝ) / (6 * (P.k : ℝ)) ≤ (J.card : ℝ))
    (dens : Fin M → Fin P.m → ℝ)
    (hdens_le1 : ∀ j ∈ J, ∀ ℓ : Fin P.m, dens j ℓ ≤ 1)
    (hdens_sum : ∀ j ∈ J, ((ε / 2) / (P.k : ℝ)) * (P.m : ℝ) ≤ ∑ ℓ : Fin P.m, dens j ℓ) :
    ∃ (M' : Nat) (ε' : ℝ) (E : Fin M' ↪ (Fin M × Fin P.m)),
      (∀ k : Fin M', (E k).1 ∈ J) ∧
      P.m ≤ 10 * M' ∧ 0 < ε' ∧ ε' ≤ 1 ∧ 1 ≤ ε' ^ 4 * (M' : ℝ) ∧
      ∀ k : Fin M', ε' ≤ dens (E k).1 (E k).2 := by
  classical
  have hk_ge := P.hk_ge
  have hk_pos : (0 : ℝ) < (P.k : ℝ) := Nat.cast_pos.mpr (by omega)
  let α : ℝ := (ε / 2) / (P.k : ℝ)
  have hα_pos : 0 < α := by positivity
  let Hsub : Fin M → Finset (Fin P.m) := fun j =>
    Finset.univ.filter fun ℓ : Fin P.m => α / 2 ≤ dens j ℓ
  let s := Nat.sqrt P.m
  have hs_ge_k10 : P.k ^ 10 ≤ s := by
    have hsq : (P.k ^ 10) ^ 2 ≤ P.m := by
      calc (P.k ^ 10) ^ 2 = P.k ^ 20 := by ring
        _ ≤ P.m := P.hm_ge
    exact Nat.le_sqrt.mpr (by simpa [sq] using hsq)
  have hs_pos : 0 < s := lt_of_lt_of_le (pow_pos (by omega) 10) hs_ge_k10
  have hs_sq_le : s * s ≤ P.m := Nat.sqrt_le P.m
  have hs_r_ge : (P.k : ℝ) ^ 10 ≤ (s : ℝ) := by exact_mod_cast hs_ge_k10
  let Ja : Finset (Fin M) := J.filter fun j => s ≤ (Hsub j).card
  let Jb : Finset (Fin M) := J.filter fun j => (Hsub j).card < s
  have hJ_split : Ja.card + Jb.card = J.card := by
    have hJb_eq : Jb = J.filter fun j => ¬ (s ≤ (Hsub j).card) := by ext j; simp [Jb]
    rw [hJb_eq]
    exact Finset.card_filter_add_card_filter_not (s := J) (p := fun j => s ≤ (Hsub j).card)
  by_cases h3a : J.card ≤ 2 * Ja.card
  · -- Case 3a: `M' = Ja.card * s`, `ε' = α / 2 = ε / (4 * k)`
    have hJa_ge : (M : ℝ) / (12 * (P.k : ℝ)) ≤ (Ja.card : ℝ) := by
      have : (J.card : ℝ) ≤ 2 * (Ja.card : ℝ) := by exact_mod_cast h3a
      linarith [show (M : ℝ) / (6 * (P.k : ℝ)) = 2 * ((M : ℝ) / (12 * (P.k : ℝ))) by ring]
    let eJa : Fin Ja.card ≃ {j : Fin M // j ∈ Ja} :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe Ja)).symm
    have hpick : ∀ k₁ : Fin Ja.card, ∃ f : Fin s ↪ Fin P.m, ∀ k₂ : Fin s, f k₂ ∈ Hsub (eJa k₁).1 := by
      intro k₁
      have hle : s ≤ (Hsub (eJa k₁).1).card := (Finset.mem_filter.mp (eJa k₁).2).2
      let eH : Fin (Hsub (eJa k₁).1).card ≃ {ℓ : Fin P.m // ℓ ∈ Hsub (eJa k₁).1} :=
        (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
      exact ⟨⟨fun k₂ => (eH ⟨k₂.val, lt_of_lt_of_le k₂.isLt hle⟩).1,
        fun a b hab => by
          have hfin : (⟨a.val, lt_of_lt_of_le a.isLt hle⟩ : Fin (Hsub (eJa k₁).1).card) =
              ⟨b.val, lt_of_lt_of_le b.isLt hle⟩ := eH.injective (Subtype.ext hab)
          exact Fin.ext (show a.val = b.val from congrArg (fun x : Fin (Hsub (eJa k₁).1).card => x.val) hfin)⟩,
        fun k₂ => (eH ⟨k₂.val, lt_of_lt_of_le k₂.isLt hle⟩).2⟩
    choose fSub hfSub using hpick
    let E : Fin (Ja.card * s) ↪ (Fin M × Fin P.m) :=
      ⟨fun k => let p := finProdFinEquiv.symm k; ((eJa p.1).1, fSub p.1 p.2), by
        intro k₁ k₂ heq
        have h1 : (eJa (finProdFinEquiv.symm k₁).1).1 = (eJa (finProdFinEquiv.symm k₂).1).1 :=
          congrArg Prod.fst heq
        have hp1 : (finProdFinEquiv.symm k₁).1 = (finProdFinEquiv.symm k₂).1 :=
          eJa.injective (Subtype.ext h1)
        have h2 : fSub (finProdFinEquiv.symm k₁).1 (finProdFinEquiv.symm k₁).2 =
            fSub (finProdFinEquiv.symm k₂).1 (finProdFinEquiv.symm k₂).2 := congrArg Prod.snd heq
        rw [hp1] at h2
        have hp2 := (fSub _).injective h2
        exact finProdFinEquiv.symm.injective (Prod.ext hp1 hp2)⟩
    refine ⟨Ja.card * s, α / 2, E, fun k => (Finset.mem_filter.mp (eJa _).2).1, ?_, by positivity, ?_, ?_, ?_⟩
    · have h120 : 120 * (P.k : ℝ) ≤ (s : ℝ) := by
        have h1 : 120 * P.k ≤ P.k ^ 10 := by
          have : 120 ≤ P.k ^ 9 := le_trans (by omega : 120 ≤ P.k) (Nat.le_self_pow (by omega) P.k)
          calc 120 * P.k ≤ P.k ^ 9 * P.k := Nat.mul_le_mul_right _ this
            _ = P.k ^ 10 := by ring
        have : (120 * P.k : ℝ) ≤ (P.k : ℝ) ^ 10 := by exact_mod_cast h1
        linarith
      have hmul : (P.m : ℝ) ≤ ((Ja.card * s : Nat) : ℝ) := by
        have hMr : (P.m : ℝ) ≤ 10 * (M : ℝ) := by exact_mod_cast hM
        have hprod : ((M : ℝ) / (12 * (P.k : ℝ))) * (120 * (P.k : ℝ)) ≤ (Ja.card : ℝ) * (s : ℝ) :=
          mul_le_mul hJa_ge h120 (by positivity) (by positivity)
        have hsimp : ((M : ℝ) / (12 * (P.k : ℝ))) * (120 * (P.k : ℝ)) = 10 * (M : ℝ) := by
          field_simp [ne_of_gt hk_pos]; ring
        rw [Nat.cast_mul]; linarith
      have : (P.m : ℝ) ≤ 10 * ((Ja.card * s : Nat) : ℝ) := by linarith
      exact_mod_cast this
    · have : (10 ^ 6 : ℝ) ≤ (P.k : ℝ) := by exact_mod_cast hk_ge
      dsimp only [α]; rw [div_le_one (by norm_num)]; rw [div_le_iff₀ hk_pos]; linarith
    · have h3072 : 3072 * (P.k : ℝ) ^ 5 ≤ (s : ℝ) := by
        have h1 : 3072 * P.k ^ 5 ≤ P.k ^ 10 := by
          have : 3072 ≤ P.k ^ 5 := le_trans (by omega : 3072 ≤ P.k) (Nat.le_self_pow (by omega) P.k)
          calc 3072 * P.k ^ 5 ≤ P.k ^ 5 * P.k ^ 5 := Nat.mul_le_mul_right _ this
            _ = P.k ^ 10 := by ring
        have : (3072 * P.k ^ 5 : ℝ) ≤ (P.k : ℝ) ^ 10 := by exact_mod_cast h1
        linarith
      have hM'_ge : (M : ℝ) * (256 * (P.k : ℝ) ^ 4) ≤ ((Ja.card * s : Nat) : ℝ) := by
        have hprod : ((M : ℝ) / (12 * (P.k : ℝ))) * (3072 * (P.k : ℝ) ^ 5) ≤ (Ja.card : ℝ) * (s : ℝ) :=
          mul_le_mul hJa_ge h3072 (by positivity) (by positivity)
        have hsimp : ((M : ℝ) / (12 * (P.k : ℝ))) * (3072 * (P.k : ℝ) ^ 5) =
            (M : ℝ) * (256 * (P.k : ℝ) ^ 4) := by field_simp [ne_of_gt hk_pos]; ring
        rw [Nat.cast_mul]; linarith
      have hcalc : (α / 2) ^ 4 * ((Ja.card * s : Nat) : ℝ) ≥ ε ^ 4 * (M : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hM'_ge (by positivity : 0 ≤ (α / 2) ^ 4)
        have h2 : (α / 2) ^ 4 * ((M : ℝ) * (256 * (P.k : ℝ) ^ 4)) = ε ^ 4 * (M : ℝ) := by
          dsimp only [α]; field_simp [ne_of_gt hk_pos]; ring
        linarith
      linarith
    · intro k
      exact (Finset.mem_filter.mp (hfSub (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)).2
  · -- Case 3b: `M' = Jb.card ≥ M / (12 * k)`, `ε' = (α / 2) * s = (ε / (4 * k)) * √m`
    have hJb_ge : (M : ℝ) / (12 * (P.k : ℝ)) ≤ (Jb.card : ℝ) := by
      have hnat : J.card ≤ 2 * Jb.card := by omega
      have : (J.card : ℝ) ≤ 2 * (Jb.card : ℝ) := by exact_mod_cast hnat
      linarith [show (M : ℝ) / (6 * (P.k : ℝ)) = 2 * ((M : ℝ) / (12 * (P.k : ℝ))) by ring]
    have hex_ℓ : ∀ j ∈ Jb, ∃ ℓ : Fin P.m, (α / 2) * (s : ℝ) ≤ dens j ℓ := by
      intro j hj
      have hjJ : j ∈ J := (Finset.mem_filter.mp hj).1
      have hjlt : (Hsub j).card < s := (Finset.mem_filter.mp hj).2
      have hsum_all : α * (P.m : ℝ) ≤ ∑ ℓ : Fin P.m, dens j ℓ := hdens_sum j hjJ
      have hsum_H : (α / 2) * (P.m : ℝ) ≤ ∑ ℓ ∈ Hsub j, dens j ℓ := by
        have hsp : ∑ ℓ : Fin P.m, dens j ℓ = (∑ ℓ ∈ Hsub j, dens j ℓ) + ∑ ℓ ∈ Finset.univ \ Hsub j, dens j ℓ := by
          rw [← Finset.sum_sdiff (Finset.subset_univ _)]; ring
        have hlow : ∑ ℓ ∈ Finset.univ \ Hsub j, dens j ℓ ≤ (P.m : ℝ) * (α / 2) := by
          calc ∑ ℓ ∈ Finset.univ \ Hsub j, dens j ℓ
              ≤ ∑ _ℓ ∈ Finset.univ \ Hsub j, (α / 2) := Finset.sum_le_sum fun ℓ hℓ => by
                  by_contra hgt; push Not at hgt
                  exact (Finset.mem_sdiff.mp hℓ).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt hgt⟩)
            _ = ((Finset.univ \ Hsub j).card : ℝ) * (α / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (P.m : ℝ) * (α / 2) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                have hle : (Finset.univ \ Hsub j).card ≤ P.m := by
                  simpa [Fintype.card_fin] using Finset.card_le_univ (Finset.univ \ Hsub j)
                exact_mod_cast hle
        linarith
      have hne_H : (Hsub j).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hsum_H
        have hm_pos : (0 : ℝ) < (P.m : ℝ) := Nat.cast_pos.mpr P.hm_pos
        nlinarith
      by_contra hnone; push Not at hnone
      have hlt_sum : ∑ ℓ ∈ Hsub j, dens j ℓ < ((Hsub j).card : ℝ) * ((α / 2) * (s : ℝ)) := by
        calc ∑ ℓ ∈ Hsub j, dens j ℓ
            < ∑ _ℓ ∈ Hsub j, ((α / 2) * (s : ℝ)) := Finset.sum_lt_sum_of_nonempty hne_H fun ℓ _ => hnone ℓ
          _ = ((Hsub j).card : ℝ) * ((α / 2) * (s : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      have hle_m : ((Hsub j).card : ℝ) * (s : ℝ) ≤ (P.m : ℝ) := by
        have hnat : (Hsub j).card * s ≤ P.m := le_trans (Nat.mul_le_mul_right s (le_of_lt hjlt)) hs_sq_le
        exact_mod_cast hnat
      have hbound : ((Hsub j).card : ℝ) * ((α / 2) * (s : ℝ)) ≤ (α / 2) * (P.m : ℝ) := by
        have := mul_le_mul_of_nonneg_left hle_m (by positivity : 0 ≤ α / 2)
        linarith [show ((Hsub j).card : ℝ) * ((α / 2) * (s : ℝ)) = (α / 2) * (((Hsub j).card : ℝ) * (s : ℝ)) by ring]
      linarith
    let eJb : Fin Jb.card ≃ {j : Fin M // j ∈ Jb} :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe Jb)).symm
    let ℓOf : Fin Jb.card → Fin P.m := fun k => Classical.choose (hex_ℓ (eJb k).1 (eJb k).2)
    let E : Fin Jb.card ↪ (Fin M × Fin P.m) :=
      ⟨fun k => ((eJb k).1, ℓOf k), fun k₁ k₂ h => eJb.injective (Subtype.ext (congrArg Prod.fst h))⟩
    have hJb_pos : 0 < Jb.card := by
      have hM_pos : (0 : ℝ) < (M : ℝ) := by
        have : 0 < M := by have := P.hm_pos; omega
        exact_mod_cast this
      have hgt0 : (0 : ℝ) < (Jb.card : ℝ) := lt_of_lt_of_le (by positivity) hJb_ge
      exact Nat.cast_pos.mp hgt0
    have hε'_le1 : (α / 2) * (s : ℝ) ≤ 1 := by
      let k₀ : Fin Jb.card := ⟨0, hJb_pos⟩
      have hle_d := Classical.choose_spec (hex_ℓ (eJb k₀).1 (eJb k₀).2)
      have hd_le1 : dens (eJb k₀).1 (ℓOf k₀) ≤ 1 :=
        hdens_le1 (eJb k₀).1 (Finset.mem_filter.mp (eJb k₀).2).1 (ℓOf k₀)
      linarith
    refine ⟨Jb.card, (α / 2) * (s : ℝ), E, fun k => (Finset.mem_filter.mp (eJb k).2).1, ?_, by positivity,
      hε'_le1, ?_, fun k => Classical.choose_spec (hex_ℓ (eJb k).1 (eJb k).2)⟩
    · have hs2_ge : (P.m : ℝ) / 2 ≤ (s : ℝ) ^ 2 := by
        have hlt : P.m < (s + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt P.m
        have hs_ge10 : 10 ≤ s := by
          have : 10 ≤ P.k ^ 10 := le_trans (by omega : 10 ≤ P.k) (Nat.le_self_pow (by omega) P.k); omega
        have h2s2 : (s + 1) ^ 2 ≤ 2 * s ^ 2 := by nlinarith
        have hreal : (P.m : ℝ) ≤ 2 * (s : ℝ) ^ 2 := by exact_mod_cast le_trans (le_of_lt hlt) h2s2
        linarith
      have hε_le : ε * (s : ℝ) ≤ 4 * (P.k : ℝ) := by
        dsimp only [α] at hε'_le1
        have : ε * (s : ℝ) / (4 * (P.k : ℝ)) ≤ 1 := by
          linarith [show (ε / 2 / (P.k : ℝ) / 2) * (s : ℝ) = ε * (s : ℝ) / (4 * (P.k : ℝ)) by ring]
        exact (div_le_one (by positivity)).mp this
      have hM_lb : (s : ℝ) ^ 4 ≤ 256 * (P.k : ℝ) ^ 4 * (M : ℝ) := by
        have h4 : (ε * (s : ℝ)) ^ 4 ≤ (4 * (P.k : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) hε_le 4
        have h1 : (s : ℝ) ^ 4 ≤ (ε ^ 4 * (M : ℝ)) * (s : ℝ) ^ 4 := by
          nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) s) 4]
        have h2 : (ε ^ 4 * (M : ℝ)) * (s : ℝ) ^ 4 = (ε * (s : ℝ)) ^ 4 * (M : ℝ) := by ring
        have h3 : (ε * (s : ℝ)) ^ 4 * (M : ℝ) ≤ (4 * (P.k : ℝ)) ^ 4 * (M : ℝ) :=
          mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg M)
        linarith [show (4 * (P.k : ℝ)) ^ 4 * (M : ℝ) = 256 * (P.k : ℝ) ^ 4 * (M : ℝ) by ring]
      have h12288 : 12288 * (P.k : ℝ) ^ 5 ≤ (P.m : ℝ) := by
        have hnat : 12288 * P.k ^ 5 ≤ P.m := by
          have h1 : 12288 ≤ P.k ^ 15 := le_trans (by omega : 12288 ≤ P.k) (Nat.le_self_pow (by omega) P.k)
          calc 12288 * P.k ^ 5 ≤ P.k ^ 15 * P.k ^ 5 := Nat.mul_le_mul_right _ h1
            _ = P.k ^ 20 := by ring
            _ ≤ P.m := P.hm_ge
        exact_mod_cast hnat
      have hm_le_Jb : (P.m : ℝ) ≤ (Jb.card : ℝ) := by
        have hs4 : (P.m : ℝ) ^ 2 / 4 ≤ (s : ℝ) ^ 4 := by nlinarith [Nat.cast_nonneg (α := ℝ) P.m]
        have hM1 : (P.m : ℝ) ^ 2 / (1024 * (P.k : ℝ) ^ 4) ≤ (M : ℝ) := by
          rw [div_le_iff₀ (by positivity)]; linarith
        have hJb1 : (P.m : ℝ) ^ 2 / (12288 * (P.k : ℝ) ^ 5) ≤ (Jb.card : ℝ) := by
          have hdiv : ((P.m : ℝ) ^ 2 / (1024 * (P.k : ℝ) ^ 4)) / (12 * (P.k : ℝ)) ≤ (M : ℝ) / (12 * (P.k : ℝ)) :=
            div_le_div_of_nonneg_right hM1 (by positivity)
          have hsimp : ((P.m : ℝ) ^ 2 / (1024 * (P.k : ℝ) ^ 4)) / (12 * (P.k : ℝ)) =
              (P.m : ℝ) ^ 2 / (12288 * (P.k : ℝ) ^ 5) := by field_simp [ne_of_gt hk_pos]; ring
          linarith
        have hm_le2 : (P.m : ℝ) ≤ (P.m : ℝ) ^ 2 / (12288 * (P.k : ℝ) ^ 5) := by
          rw [le_div_iff₀ (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) P.m]
        linarith
      have : (P.m : ℝ) ≤ 10 * (Jb.card : ℝ) := by linarith
      exact_mod_cast this
    · have hs4_big : 3072 * (P.k : ℝ) ^ 5 ≤ (s : ℝ) ^ 4 := by
        have hnat : 3072 * P.k ^ 5 ≤ s ^ 4 := by
          have h1 : 3072 * P.k ^ 5 ≤ P.k ^ 10 := by
            have : 3072 ≤ P.k ^ 5 := le_trans (by omega : 3072 ≤ P.k) (Nat.le_self_pow (by omega) P.k)
            calc 3072 * P.k ^ 5 ≤ P.k ^ 5 * P.k ^ 5 := Nat.mul_le_mul_right _ this
              _ = P.k ^ 10 := by ring
          exact le_trans h1 (le_trans hs_ge_k10 (Nat.le_self_pow (by omega) s))
        exact_mod_cast hnat
      have hprod : (M : ℝ) * (256 * (P.k : ℝ) ^ 4) ≤ (s : ℝ) ^ 4 * (Jb.card : ℝ) := by
        have h1 := mul_le_mul hs4_big hJb_ge (by positivity) (by positivity)
        have h2 : (3072 * (P.k : ℝ) ^ 5) * ((M : ℝ) / (12 * (P.k : ℝ))) = (M : ℝ) * (256 * (P.k : ℝ) ^ 4) := by
          field_simp [ne_of_gt hk_pos]; ring
        linarith
      have hcalc : ((α / 2) * (s : ℝ)) ^ 4 * (Jb.card : ℝ) = (α / 2) ^ 4 * ((s : ℝ) ^ 4 * (Jb.card : ℝ)) := by ring
      have h2 : (α / 2) ^ 4 * ((M : ℝ) * (256 * (P.k : ℝ) ^ 4)) = ε ^ 4 * (M : ℝ) := by
        dsimp only [α]; field_simp [ne_of_gt hk_pos]; ring
      have h3 := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ (α / 2) ^ 4)
      linarith

/-- **Case 3 of `CELS '18` Theorem 16 (Heavy-Factor Cases 3a & 3b):**
if some factor `p₀ ∈ fs` is `(ε / (2 * k))`-heavy on at least `M / k` segments, then with
probability `≥ 1 - exp(-P.q)` at least `M / (6 * k)` of those segments select their dense half;
splitting into Case 3a (`≥ √m` sub-segments of density `≥ ε / (4k)`) and Case 3b (`< √m` such
sub-segments, picking one sub-segment of density `≥ (ε / (4k)) * √m` per segment) reduces to the
depth-`d` inductive hypothesis with failure probability `≤ E_d + exp(-P.q)`. -/
theorem cels_thm16_case3 {n d M S : Nat} {F : Type} [Field F]
    (P : CELSParams) {ε E_d : ℝ} (hEd_nn : 0 ≤ E_d) (hM : P.m ≤ 10 * M)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hεM : 1 ≤ ε ^ 4 * (M : ℝ))
    (G : SegFamily P.m (d + 1) M n)
    (c : F) (fs : List (List (RawProdML F n d) × Finset (Fin n)))
    (ht : RawProdML.IsValid (d := d + 1) (c, fs))
    (hfan : RawProdML.InternalSumFanInLe S (d := d + 1) (c, fs))
    (p₀ : List (RawProdML F n d) × Finset (Fin n)) (hp₀ : p₀ ∈ fs)
    (hcase3 : (M : ℝ) / (P.k : ℝ) ≤ ((Finset.univ.filter fun j : Fin M =>
      ((ε / 2) / (P.k : ℝ)) * ((2 * celsNumVars P.m (d + 1) : Nat) : ℝ) ≤
        ((G.activeSet j ∩ p₀.2).card : ℝ)).card : ℝ))
    (hIH : ∀ (M' : Nat) (ε' : ℝ), P.m ≤ 10 * M' → 0 < ε' → ε' ≤ 1 → 1 ≤ ε' ^ 4 * (M' : ℝ) →
      ∀ (G' : SegFamily P.m d M' n),
        (∀ k : Fin M', ε' * ((2 * celsNumVars P.m d : Nat) : ℝ) ≤ ((G'.activeLocal k).card : ℝ)) →
        ∀ (Φ₀ : SumMLTree F n d), Φ₀.terms.length ≤ S → Φ₀.InternalSumFanInLe S →
          (multiSegProbSpace P.hm_pos d M').probOfEvent
            (fun ω' => E_d ≤ relrk (G'.liveY P.hm_pos ω') (G'.liveZ P.hm_pos ω')
              ((G'.toVarRestr P.hm_pos ω').apply Φ₀.eval)) ≤ E_d) :
    (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent
      (fun ω => E_d ≤ relrk (G.liveY P.hm_pos ω) (G.liveZ P.hm_pos ω)
        ((G.toVarRestr P.hm_pos ω).apply (RawProdML.eval (d := d + 1) (c, fs)))) ≤
      E_d + Real.exp (-P.q) := by
  classical
  let H := celsNumVars P.m (d + 1)
  let h0 := celsNumVars P.m d
  have hH_pos : 0 < H := celsNumVars_pos P.hm_pos (d + 1)
  have hh0_pos : 0 < h0 := celsNumVars_pos P.hm_pos d
  have h2h0_pos : (0 : ℝ) < ((2 * h0 : Nat) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_ge := P.hk_ge
  have hk_pos : (0 : ℝ) < (P.k : ℝ) := Nat.cast_pos.mpr (by omega)
  let α : ℝ := (ε / 2) / (P.k : ℝ)
  have hα_pos : 0 < α := by positivity
  let M_heavy : Finset (Fin M) := Finset.univ.filter fun j =>
    α * ((2 * H : Nat) : ℝ) ≤ ((G.activeSet j ∩ p₀.2).card : ℝ)
  have hex_b : ∀ j : Fin M, j ∈ M_heavy →
      ∃ b₀ : Fin 2, α * (H : ℝ) ≤ ((Finset.univ.filter fun x : Fin H =>
        G.emb j (segHalfEmb P.m (d + 1) b₀ x) ∈ G.activeSet j ∩ p₀.2).card : ℝ) := by
    intro j hj
    have hge := (Finset.mem_filter.mp hj).2
    have hsum : (Finset.univ.filter fun x : Fin H => G.emb j (segHalfEmb P.m (d + 1) 0 x) ∈ G.activeSet j ∩ p₀.2).card +
        (Finset.univ.filter fun x : Fin H => G.emb j (segHalfEmb P.m (d + 1) 1 x) ∈ G.activeSet j ∩ p₀.2).card =
        (G.activeSet j ∩ p₀.2).card := by
      have hbi : G.activeSet j ∩ p₀.2 =
          (Finset.univ.filter fun x : Fin H => G.emb j (segHalfEmb P.m (d + 1) 0 x) ∈ G.activeSet j ∩ p₀.2).image
            (fun x => G.emb j (segHalfEmb P.m (d + 1) 0 x)) ∪
          (Finset.univ.filter fun x : Fin H => G.emb j (segHalfEmb P.m (d + 1) 1 x) ∈ G.activeSet j ∩ p₀.2).image
            (fun x => G.emb j (segHalfEmb P.m (d + 1) 1 x)) := by
        ext v; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hv
          obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hv).1
          obtain ⟨b₀, x, rfl⟩ := segHalfEmb_cover P.hm_pos (d + 1) u
          fin_cases b₀
          · left; exact ⟨x, hv, rfl⟩
          · right; exact ⟨x, hv, rfl⟩
        · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) <;> exact hx
      have hdisj : Disjoint
          ((Finset.univ.filter fun x : Fin H => G.emb j (segHalfEmb P.m (d + 1) 0 x) ∈ G.activeSet j ∩ p₀.2).image
            (fun x => G.emb j (segHalfEmb P.m (d + 1) 0 x)))
          ((Finset.univ.filter fun x : Fin H => G.emb j (segHalfEmb P.m (d + 1) 1 x) ∈ G.activeSet j ∩ p₀.2).image
            (fun x => G.emb j (segHalfEmb P.m (d + 1) 1 x))) := by
        rw [Finset.disjoint_left]; intro v h1 h2
        obtain ⟨x₀, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨x₁, _, heq⟩ := Finset.mem_image.mp h2
        exact Finset.disjoint_left.mp (segHalfEmb_disjoint (m := P.m) (d := d + 1) (by decide : (0 : Fin 2) ≠ 1))
          (Finset.mem_image.mpr ⟨x₀, Finset.mem_univ _, rfl⟩)
          (Finset.mem_image.mpr ⟨x₁, Finset.mem_univ _, (G.emb j).injective heq⟩)
      conv_rhs => rw [hbi]
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun _ _ h => (segHalfEmb P.m (d + 1) 0).injective ((G.emb j).injective h)),
        Finset.card_image_of_injective _ (fun _ _ h => (segHalfEmb P.m (d + 1) 1).injective ((G.emb j).injective h))]
    have hsum_r : ((Finset.univ.filter fun x : Fin H =>
        G.emb j (segHalfEmb P.m (d + 1) 0 x) ∈ G.activeSet j ∩ p₀.2).card : ℝ) +
        ((Finset.univ.filter fun x : Fin H => G.emb j (segHalfEmb P.m (d + 1) 1 x) ∈ G.activeSet j ∩ p₀.2).card : ℝ) =
        ((G.activeSet j ∩ p₀.2).card : ℝ) := by exact_mod_cast hsum
    have h2H : ((2 * H : Nat) : ℝ) = 2 * (H : ℝ) := by push_cast; ring
    rw [h2H] at hge
    by_cases h0ge : α * (H : ℝ) ≤ ((Finset.univ.filter fun x : Fin H =>
        G.emb j (segHalfEmb P.m (d + 1) 0 x) ∈ G.activeSet j ∩ p₀.2).card : ℝ)
    · exact ⟨0, h0ge⟩
    · exact ⟨1, by linarith⟩
  let b : Fin M → Fin 2 := fun j => if hj : j ∈ M_heavy then Classical.choose (hex_b j hj) else 0
  let Ev : (Fin M → SegSample P.m (d + 1)) → Prop := fun ω =>
    E_d ≤ relrk (G.liveY P.hm_pos ω) (G.liveZ P.hm_pos ω)
      ((G.toVarRestr P.hm_pos ω).apply (RawProdML.eval (d := d + 1) (c, fs)))
  let Jof : (Fin M → SegSample P.m (d + 1)) → Finset (Fin M) :=
    fun ω => M_heavy.filter fun j => segInHalf (b j) (ω j) = true
  let E_few : (Fin M → SegSample P.m (d + 1)) → Prop := fun ω =>
    ((Jof ω).card : ℝ) < (M : ℝ) / (6 * (P.k : ℝ))
  have hsplit : (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent Ev ≤
      (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent
        (fun ω => (M : ℝ) / (6 * (P.k : ℝ)) ≤ ((Jof ω).card : ℝ) ∧ Ev ω) +
      (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent E_few := by
    have hor := (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent_or_le
      (fun ω => (M : ℝ) / (6 * (P.k : ℝ)) ≤ ((Jof ω).card : ℝ) ∧ Ev ω) E_few
    refine le_trans ((multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent_mono fun ω hEv => ?_) hor
    by_cases hlt : ((Jof ω).card : ℝ) < (M : ℝ) / (6 * (P.k : ℝ))
    · exact Or.inr hlt
    · exact Or.inl ⟨not_lt.mp hlt, hEv⟩
  -- Bound 1: Pr[|J_act| < M / (6 * k)] ≤ exp(-P.q) via Chernoff
  have hfew_le : (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent E_few ≤ Real.exp (-P.q) := by
    let Wh : Fin M → SegSample P.m (d + 1) → Bool := fun j s => decide (j ∈ M_heavy) && segInHalf (b j) s
    let μ : ℝ := ∑ j : Fin M, (segProbSpace P.hm_pos (d + 1)).probOfEvent (fun s => Wh j s = true)
    have hμ_eq : μ = (M_heavy.card : ℝ) / 3 := by
      have hterm : ∀ j : Fin M,
          (segProbSpace P.hm_pos (d + 1)).probOfEvent (fun s => Wh j s = true) =
            if j ∈ M_heavy then (1 / 3 : ℝ) else 0 := by
        intro j
        by_cases hj : j ∈ M_heavy
        · simp only [Wh, hj, decide_true, Bool.true_and, ↓reduceIte]
          exact segProbSpace_inHalf P.hm_pos (d + 1) (b j)
        · simp only [Wh, hj, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          unfold FinProbSpace.probOfEvent; simp
      simp_rw [μ, hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]; ring
    have hch := chernoff_lower_tail (fun _ : Fin M => segProbSpace P.hm_pos (d + 1)) Wh (ε := 1 / 2) (by norm_num)
    have hmono : (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent E_few ≤
        (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent
          (fun ω => (∑ j : Fin M, if Wh j (ω j) then (1 : ℝ) else 0) ≤ (1 - 1 / 2) * μ) := by
      refine (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent_mono fun ω hlt => ?_
      have hsum : (∑ j : Fin M, if Wh j (ω j) then (1 : ℝ) else 0) = ((Jof ω).card : ℝ) := by
        have hfilt : Finset.univ.filter (fun j : Fin M => Wh j (ω j) = true) = Jof ω := by ext j; simp [Wh, Jof]
        rw [← hfilt]; simp
      have hge : (M : ℝ) / (6 * (P.k : ℝ)) ≤ (1 - 1 / 2) * μ := by
        rw [hμ_eq]
        have h1 : (M : ℝ) / (6 * (P.k : ℝ)) = (1 / 6 : ℝ) * ((M : ℝ) / (P.k : ℝ)) := by ring
        have h2 : (1 - 1 / 2 : ℝ) * ((M_heavy.card : ℝ) / 3) = (1 / 6 : ℝ) * (M_heavy.card : ℝ) := by ring
        linarith
      linarith
    refine le_trans hmono (le_trans hch (Real.exp_le_exp.mpr ?_))
    change -((1 / 2 : ℝ) ^ 2 / 2) * μ ≤ -P.q
    rw [hμ_eq]
    have hMk_huge : 24 * P.q ≤ (M : ℝ) / (P.k : ℝ) := by
      rw [le_div_iff₀ hk_pos]
      have hq_k := P.hq_le_k
      have hnat : 240 * P.k ^ 2 ≤ P.m := by
        have h1 : 240 ≤ P.k ^ 18 := le_trans (by omega : 240 ≤ P.k) (Nat.le_self_pow (by omega) P.k)
        calc 240 * P.k ^ 2 ≤ P.k ^ 18 * P.k ^ 2 := Nat.mul_le_mul_right _ h1
          _ = P.k ^ 20 := by ring
          _ ≤ P.m := P.hm_ge
      have hreal : 240 * (P.k : ℝ) ^ 2 ≤ 10 * (M : ℝ) := by exact_mod_cast le_trans hnat hM
      nlinarith
    linarith
  -- Bound 2: Partition by exact active set `J_act = Jof ω` (`|J_act| ≥ M / (6 * k)`)
  let GoodJs : Finset (Finset (Fin M)) :=
    M_heavy.powerset.filter fun J => (M : ℝ) / (6 * (P.k : ℝ)) ≤ (J.card : ℝ)
  have hpart : (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent
      (fun ω => (M : ℝ) / (6 * (P.k : ℝ)) ≤ ((Jof ω).card : ℝ) ∧ Ev ω) =
      ∑ J ∈ GoodJs, (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent (fun ω => Jof ω = J ∧ Ev ω) := by
    unfold FinProbSpace.probOfEvent
    have hbi : (Finset.univ.filter fun ω => (M : ℝ) / (6 * (P.k : ℝ)) ≤ ((Jof ω).card : ℝ) ∧ Ev ω) =
        GoodJs.biUnion fun J => Finset.univ.filter fun ω => Jof ω = J ∧ Ev ω := by
      ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, GoodJs,
        Finset.mem_powerset]
      exact ⟨fun ⟨hge, hEv⟩ => ⟨Jof ω, ⟨Finset.filter_subset _ _, hge⟩, rfl, hEv⟩,
        fun ⟨_, ⟨_, hge⟩, hEq, hEv⟩ => ⟨hEq ▸ hge, hEv⟩⟩
    rw [hbi, Finset.sum_biUnion]
    intro J₁ _ J₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro ω h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
  have hslice : ∀ J ∈ GoodJs,
      (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent (fun ω => Jof ω = J ∧ Ev ω) ≤
        E_d * (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent (fun ω => Jof ω = J) := by
    intro J hJ
    obtain ⟨hJpow, hJcard⟩ := Finset.mem_filter.mp hJ
    have hJsub : J ⊆ M_heavy := Finset.mem_powerset.mp hJpow
    let dens : Fin M → Fin P.m → ℝ := fun j ℓ =>
      ((Finset.univ.filter fun u : Fin (2 * h0) =>
        G.emb j (segHalfEmb P.m (d + 1) (b j) (celsTopSegEmb P.m d ℓ u)) ∈ G.activeSet j ∩ p₀.2).card : ℝ) /
        ((2 * h0 : Nat) : ℝ)
    have hdens_le1 : ∀ j ∈ J, ∀ ℓ : Fin P.m, dens j ℓ ≤ 1 := fun j _ ℓ => by
      rw [div_le_one h2h0_pos]
      have hle : (Finset.univ.filter fun u : Fin (2 * h0) =>
          G.emb j (segHalfEmb P.m (d + 1) (b j) (celsTopSegEmb P.m d ℓ u)) ∈ G.activeSet j ∩ p₀.2).card ≤ 2 * h0 := by
        simpa [Fintype.card_fin] using Finset.card_le_univ (Finset.univ.filter fun u : Fin (2 * h0) =>
          G.emb j (segHalfEmb P.m (d + 1) (b j) (celsTopSegEmb P.m d ℓ u)) ∈ G.activeSet j ∩ p₀.2)
      exact_mod_cast hle
    have hdens_sum : ∀ j ∈ J, α * (P.m : ℝ) ≤ ∑ ℓ : Fin P.m, dens j ℓ := fun j hjJ => by
      have hjM : j ∈ M_heavy := hJsub hjJ
      have hb_ge : α * (H : ℝ) ≤ ((Finset.univ.filter fun x : Fin H =>
          G.emb j (segHalfEmb P.m (d + 1) (b j) x) ∈ G.activeSet j ∩ p₀.2).card : ℝ) := by
        have hspec := Classical.choose_spec (hex_b j hjM)
        simpa only [b, hjM, ↓reduceDIte] using hspec
      rw [← Finset.sum_div, le_div_iff₀ h2h0_pos]
      have hsum_eq : (∑ ℓ : Fin P.m,
          ((Finset.univ.filter fun u : Fin (2 * h0) =>
            G.emb j (segHalfEmb P.m (d + 1) (b j) (celsTopSegEmb P.m d ℓ u)) ∈ G.activeSet j ∩ p₀.2).card : ℝ)) =
          ((Finset.univ.filter fun x : Fin H =>
            G.emb j (segHalfEmb P.m (d + 1) (b j) x) ∈ G.activeSet j ∩ p₀.2).card : ℝ) := by
        exact_mod_cast seg_half_subseg_sum P.hm_pos G p₀.2 j (b j)
      rw [hsum_eq]
      have hH_eq : (H : ℝ) = (P.m : ℝ) * ((2 * h0 : Nat) : ℝ) := by
        have hnat : H = P.m * (2 * h0) := by dsimp only [H, h0]; rw [celsNumVars_succ]; ring
        exact_mod_cast hnat
      rw [hH_eq] at hb_ge; linarith
    obtain ⟨M', ε', E, hE_J, hM'_ge, hε'0, hε'1, hε'M', hdens'⟩ :=
      cels_case3_extract_subsegs P hM hε0 hε1 hεM J hJcard dens hdens_le1 hdens_sum
    let P_out : (Fin M → SegSample P.m (d + 1)) → Prop := fun ω =>
      ∀ j ∈ M_heavy \ J, segInHalf (b j) (ω j) = false
    have hP_inv : ∀ ω_out ω', (∀ j ∈ J, segInHalf (b j) (ω_out j) = true) →
        (P_out (patchSubsegs P.hm_pos E b ω_out ω') ↔ P_out ω_out) := by
      intro ω_out ω' _
      have hsame : ∀ j ∉ J, patchSubsegs P.hm_pos E b ω_out ω' j = ω_out j := by
        intro j hjn
        unfold patchSubsegs
        by_cases hinh : segInHalf (b j) (ω_out j) = true
        · simp only [hinh, ↓reduceIte]
          have hnex : ∀ ℓ, ¬ ∃ k : Fin M', E k = (j, ℓ) := by
            rintro ℓ ⟨k, hk⟩
            have hfst : (E k).1 = j := congrArg Prod.fst hk
            exact hjn (hfst ▸ hE_J k)
          let defS : Fin P.m → SegSample P.m d :=
            fun _ => .inr (.inr (⟨0, celsNumVars_pos P.hm_pos d⟩, ⟨0, celsNumVars_pos P.hm_pos d⟩))
          have hfun : (fun ℓ => if h : ∃ k : Fin M', E k = (j, ℓ) then ω' (Classical.choose h)
              else segUnpackSub (ω_out j) defS ℓ) = segUnpackSub (ω_out j) defS := by
            funext ℓ; simp only [hnex ℓ, ↓reduceDIte]
          rw [hfun, segPackSub_unpack hinh]
        · simp only [hinh, Bool.false_eq_true, ↓reduceIte]
      constructor <;> intro h j hj
      · rw [← hsame j (Finset.mem_sdiff.mp hj).2]; exact h j hj
      · rw [hsame j (Finset.mem_sdiff.mp hj).2]; exact h j hj
    have hJof_iff : ∀ ω, Jof ω = J ↔ (P_out ω ∧ ∀ j ∈ J, segInHalf (b j) (ω j) = true) := by
      intro ω; constructor
      · intro hEq
        refine ⟨fun j hj => ?_, fun j hj => (Finset.mem_filter.mp (show j ∈ Jof ω by rwa [hEq])).2⟩
        cases h : segInHalf (b j) (ω j)
        · rfl
        · exfalso; exact (Finset.mem_sdiff.mp hj).2
            (hEq ▸ Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hj).1, h⟩)
      · rintro ⟨hP, hact⟩; ext j; simp only [Jof, Finset.mem_filter]
        constructor
        · intro ⟨hjM, ht⟩; by_contra hjn
          have := hP j (Finset.mem_sdiff.mpr ⟨hjM, hjn⟩); rw [ht] at this; cases this
        · intro hj; exact ⟨hJsub hj, hact j hj⟩
    have hsub := multiSeg_cond_subsegs P.hm_pos J b E hE_J P_out Ev hP_inv hEd_nn ?_
    · have hEq1 : (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent (fun ω => Jof ω = J ∧ Ev ω) =
          (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent
            (fun ω => P_out ω ∧ (∀ j ∈ J, segInHalf (b j) (ω j) = true) ∧ Ev ω) := by
        unfold FinProbSpace.probOfEvent; congr 1; ext ω; simp [hJof_iff ω, and_assoc]
      have hEq2 : (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent (fun ω => Jof ω = J) =
          (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent
            (fun ω => P_out ω ∧ ∀ j ∈ J, segInHalf (b j) (ω j) = true) := by
        unfold FinProbSpace.probOfEvent; congr 1; ext ω; simp [hJof_iff ω]
      rw [hEq1, hEq2]; exact hsub
    · intro ω_out _ hact_out
      have hact_E : ∀ k : Fin M', segInHalf (b (E k).1) (ω_out (E k).1) = true :=
        fun k => hact_out (E k).1 (hE_J k)
      let G' := subSegFamily P.hm_pos G p₀.2 b E ω_out
      let r_out : Fin n → Option F := subConstRestr P.hm_pos G p₀.2 b E ω_out
      let Φ₀ : SumMLTree F n d := ⟨p₀.1, fun t ht' => ((ht.2 p₀ hp₀).2 t ht').1⟩
      let Φ₀' := applyConstRestrTree r_out Φ₀
      have hG'_dens : ∀ k : Fin M',
          ε' * ((2 * celsNumVars P.m d : Nat) : ℝ) ≤ ((G'.activeLocal k).card : ℝ) := fun k =>
        (le_div_iff₀ h2h0_pos).mp (hdens' k)
      have hΦ₀'_len : Φ₀'.terms.length ≤ S := by
        rw [applyConstRestrTree_length]; exact (hfan p₀ hp₀).1
      have hΦ₀'_fan : Φ₀'.InternalSumFanInLe S :=
        applyConstRestrTree_internalSumFanInLe r_out (hfan p₀ hp₀).2
      refine le_trans ((multiSegProbSpace P.hm_pos d M').probOfEvent_mono fun ω' hEv => ?_)
        (hIH M' ε' hM'_ge hε'0 hε'1 hε'M' G' hG'_dens Φ₀' hΦ₀'_len hΦ₀'_fan)
      exact le_trans hEv (subSeg_relrk_term_le P.hm_pos G c fs ht p₀ hp₀ b E ω_out hact_E ω')
  have hmain_le : (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent
      (fun ω => (M : ℝ) / (6 * (P.k : ℝ)) ≤ ((Jof ω).card : ℝ) ∧ Ev ω) ≤ E_d := by
    rw [hpart]
    calc ∑ J ∈ GoodJs, (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent (fun ω => Jof ω = J ∧ Ev ω)
        ≤ ∑ J ∈ GoodJs, E_d * (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent (fun ω => Jof ω = J) :=
          Finset.sum_le_sum hslice
      _ = E_d * ∑ J ∈ GoodJs, (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent (fun ω => Jof ω = J) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ E_d * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ hEd_nn
          have hsum_eq : ∑ J ∈ GoodJs, (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent (fun ω => Jof ω = J) =
              (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent (fun ω => Jof ω ∈ GoodJs) := by
            unfold FinProbSpace.probOfEvent
            have hbi : (Finset.univ.filter fun ω => Jof ω ∈ GoodJs) =
                GoodJs.biUnion fun J => Finset.univ.filter fun ω => Jof ω = J := by ext ω; simp
            rw [hbi, Finset.sum_biUnion]
            intro J₁ _ J₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro ω h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
          rw [hsum_eq]
          exact (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent_le_one _
      _ = E_d := mul_one E_d
  linarith

/-!
## Section 3. Main Hierarchy Theorems (`CELS '18` Thm. 16, Thm. 13, Cor. 14–15)
-/

/-- Inductive relative-rank threshold `E(P, Δ, d) = exp(-P.q * (2*Δ - d) / (2*Δ))` for `d < Δ`. -/
noncomputable def celsThresh (P : CELSParams) (Δ d : Nat) : ℝ :=
  Real.exp (-P.q * ((2 * Δ - d : Nat) : ℝ) / (2 * (Δ : ℝ)))

private theorem celsThresh_zero (P : CELSParams) {Δ : Nat} (hΔ : 1 ≤ Δ) :
    celsThresh P Δ 0 = Real.exp (-P.q) := by
  unfold celsThresh
  congr 1
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr (by omega)
  simp only [Nat.sub_zero, Nat.cast_mul, Nat.cast_ofNat]
  field_simp [ne_of_gt hΔpos]

private theorem celsThresh_step (P : CELSParams) {Δ d : Nat} (hΔ : 1 ≤ Δ) (hd : d < Δ) :
    Real.exp (P.q / (2 * (Δ : ℝ))) * celsThresh P Δ d = celsThresh P Δ (d + 1) := by
  unfold celsThresh
  rw [← Real.exp_add]
  congr 1
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsub : ((2 * Δ - d : Nat) : ℝ) = ((2 * Δ - (d + 1) : Nat) : ℝ) + 1 := by
    exact_mod_cast (show 2 * Δ - d = (2 * Δ - (d + 1)) + 1 by omega)
  rw [hsub]
  field_simp [ne_of_gt hΔpos]; ring

private theorem celsThresh_ge_exp_neg_q (P : CELSParams) {Δ d : Nat} (hΔ : 1 ≤ Δ) (hd : d < Δ) :
    Real.exp (-P.q) ≤ celsThresh P Δ d := by
  unfold celsThresh
  apply Real.exp_le_exp.mpr
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hle : ((2 * Δ - d : Nat) : ℝ) ≤ 2 * (Δ : ℝ) := by
    have : 2 * Δ - d ≤ 2 * Δ := by omega
    exact_mod_cast this
  rw [le_div_iff₀ (by positivity)]
  have hq : 0 ≤ P.q := by linarith [P.hq_ge]
  nlinarith

private theorem celsThresh_lt_one (P : CELSParams) {Δ d : Nat} (hΔ : 1 ≤ Δ) (hd : d < Δ) :
    celsThresh P Δ d < 1 := by
  unfold celsThresh
  rw [Real.exp_lt_one_iff]
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnum : (0 : ℝ) < ((2 * Δ - d : Nat) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq : 0 < P.q := by linarith [P.hq_ge]
  exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)

/-- **Main Inductive Relative-Rank Tail Bound (`CELS '18` Theorem 16):**
for every field `F`, parameter contract `P : CELSParams`, ambient product depth `Δ ≥ 1`, level
`d < Δ`, fan-in bound `S` with `3 * S ≤ exp(P.q / (2 * Δ))`, `M ≥ P.m / 10` disjoint
`X^{(d+1)}`-segments of active density `ε` (`1 ≤ ε^4 * M`), and every `(ΣΠ)^{d+1} Σ` tree
`Φ : SumMLTree F n d` with `Φ.terms.length ≤ S` and `Φ.InternalSumFanInLe S`:
`Pr[relrk (liveY, liveZ) (Φ | ρ) ≥ celsThresh P Δ d] ≤ celsThresh P Δ d`.
Here `P.q > 0` plays the positive role of `k^{+0.1}` (guarding against the `k^{-0.1}` sign typo in
`arXiv:1804.02520` Theorem 16). -/
theorem cels_thm16 {n : Nat} {F : Type} [Field F]
    (P : CELSParams) (Δ : Nat) (hΔ : 1 ≤ Δ) {S : Nat}
    (hS : 3 * (S : ℝ) ≤ Real.exp (P.q / (2 * (Δ : ℝ)))) :
    ∀ (d : Nat), d < Δ →
      ∀ (M : Nat) (ε : ℝ), P.m ≤ 10 * M → 0 < ε → ε ≤ 1 → 1 ≤ ε ^ 4 * (M : ℝ) →
        ∀ (G : SegFamily P.m d M n),
          (∀ j : Fin M, ε * ((2 * celsNumVars P.m d : Nat) : ℝ) ≤ ((G.activeLocal j).card : ℝ)) →
          ∀ (Φ : SumMLTree F n d), Φ.terms.length ≤ S → Φ.InternalSumFanInLe S →
            (multiSegProbSpace P.hm_pos d M).probOfEvent
              (fun ω => celsThresh P Δ d ≤
                relrk (G.liveY P.hm_pos ω) (G.liveZ P.hm_pos ω)
                  ((G.toVarRestr P.hm_pos ω).apply Φ.eval)) ≤
              celsThresh P Δ d := by
  intro d
  induction d with
  | zero =>
      intro _ M ε hM hε0 _ _ G hdens Φ hlen _
      rw [celsThresh_zero P hΔ]
      have hact : ∀ j : Fin M, (G.activeLocal j).Nonempty := fun j => by
        refine Finset.card_pos.mp ?_
        have h1 := hdens j
        have hpos : (0 : ℝ) < ε * ((2 * celsNumVars P.m 0 : Nat) : ℝ) := by
          have : 0 < 2 * celsNumVars P.m 0 := by have := celsNumVars_pos P.hm_pos 0; omega
          exact mul_pos hε0 (Nat.cast_pos.mpr this)
        exact Nat.cast_pos.mp (lt_of_lt_of_le hpos h1)
      have hS_le : (Φ.terms.length : ℝ) ≤ Real.exp P.q := by
        have h1 : (Φ.terms.length : ℝ) ≤ (S : ℝ) := by exact_mod_cast hlen
        have h2 : Real.exp (P.q / (2 * (Δ : ℝ))) ≤ Real.exp P.q := by
          apply Real.exp_le_exp.mpr
          have hΔr : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
          rw [div_le_iff₀ (by positivity)]
          nlinarith [P.hq_ge]
        linarith
      exact cels_thm16_base P hM G hact Φ hS_le
  | succ d ih =>
      intro hd M ε hM hε0 hε1 hεM G hdens Φ hlen hfan
      classical
      have hd_lt : d < Δ := by omega
      have hIH := ih hd_lt
      have hEd_nn : 0 ≤ celsThresh P Δ d := Real.exp_nonneg _
      have hEd_ge_q : Real.exp (-P.q) ≤ celsThresh P Δ d := celsThresh_ge_exp_neg_q P hΔ hd_lt
      -- Bound every single product term `t ∈ Φ.terms` by `3 * celsThresh P Δ d` via Cases 0/2/3/1
      have hterm : ∀ t ∈ Φ.terms,
          (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent
            (fun ω => celsThresh P Δ d ≤
              relrk (G.liveY P.hm_pos ω) (G.liveZ P.hm_pos ω)
                ((G.toVarRestr P.hm_pos ω).apply (RawProdML.eval t))) ≤
            3 * celsThresh P Δ d := by
        intro t ht_mem
        rcases t with ⟨c, fs⟩
        have ht_val : RawProdML.IsValid (d := d + 1) (c, fs) := Φ.valid _ ht_mem
        have ht_fan : RawProdML.InternalSumFanInLe S (d := d + 1) (c, fs) := hfan _ ht_mem
        by_cases h0 : (M : ℝ) / 20 ≤ ((Finset.univ.filter fun j : Fin M =>
            (ε / 2) * ((2 * celsNumVars P.m (d + 1) : Nat) : ℝ) ≤
              ((G.activeSet j \ RawProdML.vars (d := d + 1) (c, fs)).card : ℝ)).card : ℝ)
        · have hc0 := cels_thm16_case0 P hM hε0 hε1 hεM G (c, fs) ht_val h0
          have hmo : (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent
              (fun ω => celsThresh P Δ d ≤
                relrk (G.liveY P.hm_pos ω) (G.liveZ P.hm_pos ω)
                  ((G.toVarRestr P.hm_pos ω).apply (RawProdML.eval (d := d + 1) (c, fs)))) ≤
              (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent
              (fun ω => Real.exp (-P.q) ≤
                relrk (G.liveY P.hm_pos ω) (G.liveZ P.hm_pos ω)
                  ((G.toVarRestr P.hm_pos ω).apply (RawProdML.eval (d := d + 1) (c, fs)))) :=
            (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent_mono fun ω hω => le_trans hEd_ge_q hω
          linarith
        · by_cases h2 : (M : ℝ) / 4 ≤ ((Finset.univ.filter fun j : Fin M =>
              ∃ p ∈ fs, ((2 * celsNumVars P.m (d + 1) : Nat) : ℝ) / 4 <
                ((G.activeSet j ∩ p.2).card : ℝ)).card : ℝ)
          · have hc2 := cels_thm16_case2 P hEd_nn hM G c fs ht_val ht_fan h2 hIH
            linarith
          · by_cases h3 : ∃ p ∈ fs, (M : ℝ) / (P.k : ℝ) < ((Finset.univ.filter fun j : Fin M =>
                ((ε / 2) / (P.k : ℝ)) * ((2 * celsNumVars P.m (d + 1) : Nat) : ℝ) ≤
                  ((G.activeSet j ∩ p.2).card : ℝ)).card : ℝ)
            · obtain ⟨p₀, hp₀, hgt3⟩ := h3
              have hc3 := cels_thm16_case3 P hEd_nn hM hε0 hε1 hεM G c fs ht_val ht_fan p₀ hp₀
                (le_of_lt hgt3) hIH
              linarith
            · push Not at h0 h2 h3
              have hc1 := cels_thm16_case1 P hM hε0 hε1 hεM G hdens c fs ht_val h0 h2 h3
              have hmo : (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent
                  (fun ω => celsThresh P Δ d ≤
                    relrk (G.liveY P.hm_pos ω) (G.liveZ P.hm_pos ω)
                      ((G.toVarRestr P.hm_pos ω).apply (RawProdML.eval (d := d + 1) (c, fs)))) ≤
                  (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent
                  (fun ω => Real.exp (-P.q) ≤
                    relrk (G.liveY P.hm_pos ω) (G.liveZ P.hm_pos ω)
                      ((G.toVarRestr P.hm_pos ω).apply (RawProdML.eval (d := d + 1) (c, fs)))) :=
                (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent_mono fun ω hω => le_trans hEd_ge_q hω
              linarith
      -- Union bound over `≤ S` terms of `Φ`
      have hmono : (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent
          (fun ω => celsThresh P Δ (d + 1) ≤
            relrk (G.liveY P.hm_pos ω) (G.liveZ P.hm_pos ω)
              ((G.toVarRestr P.hm_pos ω).apply Φ.eval)) ≤
          (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent
            (fun ω => ∃ i ∈ (Finset.univ : Finset (Fin Φ.terms.length)),
              celsThresh P Δ d ≤
                relrk (G.liveY P.hm_pos ω) (G.liveZ P.hm_pos ω)
                  ((G.toVarRestr P.hm_pos ω).apply (RawProdML.eval (Φ.terms[i])))) := by
        refine (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent_mono fun ω hω => ?_
        by_contra hnone; push Not at hnone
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
          · rw [List.map_map]
            have hof : (List.ofFn fun i : Fin Φ.terms.length => Φ.terms[i]) = Φ.terms :=
              List.ofFn_getElem (xs := Φ.terms)
            rw [hof]; rfl
          · rw [List.map_ofFn, List.sum_ofFn]; rfl
        by_cases h0len : Φ.terms.length = 0
        · have h0eval : Φ.eval = 0 := by
            unfold SumMLTree.eval; rw [List.eq_nil_of_length_eq_zero h0len]; simp
          rw [h0eval, map_zero] at hω
          have hr0 : relrk (G.liveY P.hm_pos ω) (G.liveZ P.hm_pos ω) (0 : MvPolynomial (Fin n) F) = 0 := by
            unfold relrk
            have hm0 : partMatrix (G.liveY P.hm_pos ω) (G.liveZ P.hm_pos ω) (0 : MvPolynomial (Fin n) F) = 0 := by
              ext r col; simp [partMatrix]
            rw [hm0]; simp
          have hpos_th : 0 < celsThresh P Δ (d + 1) := Real.exp_pos _
          linarith
        · have hne : (Finset.univ : Finset (Fin Φ.terms.length)).Nonempty :=
            Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero h0len⟩⟩
          have hstrict : ∑ i : Fin Φ.terms.length,
              relrk (G.liveY P.hm_pos ω) (G.liveZ P.hm_pos ω)
                ((G.toVarRestr P.hm_pos ω).apply (RawProdML.eval (Φ.terms[i]))) <
              (Φ.terms.length : ℝ) * celsThresh P Δ d := by
            calc ∑ i : Fin Φ.terms.length, _
                < ∑ _i : Fin Φ.terms.length, celsThresh P Δ d :=
                  Finset.sum_lt_sum_of_nonempty hne fun i _ => hnone i (Finset.mem_univ _)
              _ = (Φ.terms.length : ℝ) * celsThresh P Δ d := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hstep := celsThresh_step P hΔ hd_lt
          have hlen_r : (Φ.terms.length : ℝ) ≤ Real.exp (P.q / (2 * (Δ : ℝ))) := by
            have : (Φ.terms.length : ℝ) ≤ (S : ℝ) := by exact_mod_cast hlen
            linarith
          have hprod_le : (Φ.terms.length : ℝ) * celsThresh P Δ d ≤ celsThresh P Δ (d + 1) := by
            rw [← hstep]; exact mul_le_mul_of_nonneg_right hlen_r hEd_nn
          linarith
      calc (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent _
          ≤ (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent _ := hmono
        _ ≤ ∑ i : Fin Φ.terms.length,
              (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent
                (fun ω => celsThresh P Δ d ≤
                  relrk (G.liveY P.hm_pos ω) (G.liveZ P.hm_pos ω)
                    ((G.toVarRestr P.hm_pos ω).apply (RawProdML.eval (Φ.terms[i])))) :=
              (multiSegProbSpace P.hm_pos (d + 1) M).probOfEvent_biUnion_le Finset.univ _
        _ ≤ ∑ _i : Fin Φ.terms.length, (3 * celsThresh P Δ d) :=
              Finset.sum_le_sum fun i _ => hterm (Φ.terms[i]) (List.getElem_mem _)
        _ = (3 * (Φ.terms.length : ℝ)) * celsThresh P Δ d := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ ≤ Real.exp (P.q / (2 * (Δ : ℝ))) * celsThresh P Δ d := by
              refine mul_le_mul_of_nonneg_right ?_ hEd_nn
              have : (Φ.terms.length : ℝ) ≤ (S : ℝ) := by exact_mod_cast hlen
              linarith
        _ = celsThresh P Δ (d + 1) := celsThresh_step P hΔ hd_lt

/-- **Product-Depth-`Δ` Exponential Lower Bound (`CELS '18` Theorem 13):**
over every field `F`, every parameter contract `P : CELSParams`, and every `Δ ≥ 1`, every
syntactically multilinear `MultilinAC0Circuit F (celsNumVars P.m Δ)` of product depth `≤ Δ`
computing `celsPoly F P.m Δ` has size strictly exceeding `exp(P.q / (2 * Δ)) / 3`. -/
theorem cels_thm13 {F : Type} [Field F] (P : CELSParams) {Δ : Nat} (hΔ : 1 ≤ Δ)
    (C : MultilinAC0Circuit F (celsNumVars P.m Δ))
    (hpd : C.prodDepth C.output ≤ Δ) (heval : C.eval = celsPoly F P.m Δ) :
    Real.exp (P.q / (2 * (Δ : ℝ))) / 3 < (C.size : ℝ) := by
  by_contra hle; push Not at hle
  have hS : 3 * (C.size : ℝ) ≤ Real.exp (P.q / (2 * (Δ : ℝ))) := by linarith
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Δ ≠ 0)
  obtain ⟨Φ, hlen, hfan, hΦeval⟩ := C.exists_sumMLTree hpd
  let Gtop : SegFamily P.m d P.m (celsNumVars P.m (d + 1)) :=
    { emb := celsTopSegEmb P.m d
      disjoint_segs := fun hne => celsTopSegEmb_disjoint hne
      activeLocal := fun _ => Finset.univ
      yExt := ∅
      zExt := ∅
      disjoint_yzExt := Finset.disjoint_empty_left _
      disjoint_yExt_segs := fun _ => Finset.disjoint_empty_left _
      disjoint_zExt_segs := fun _ => Finset.disjoint_empty_left _ }
  have hdens : ∀ j : Fin P.m,
      (1 : ℝ) * ((2 * celsNumVars P.m d : Nat) : ℝ) ≤ ((Gtop.activeLocal j).card : ℝ) := by
    intro j; simp [Gtop, Finset.card_univ, Fintype.card_fin]
  have h1m : 1 ≤ (1 : ℝ) ^ 4 * (P.m : ℝ) := by
    have : (1 : ℝ) ≤ (P.m : ℝ) := by exact_mod_cast P.hm_pos
    linarith
  have hprob := cels_thm16 P (d + 1) (by omega) hS d (by omega) P.m 1 (by omega)
    zero_lt_one (le_refl 1) h1m Gtop hdens Φ hlen hfan
  have hall_one : ∀ ω : Fin P.m → SegSample P.m d,
      relrk (Gtop.liveY P.hm_pos ω) (Gtop.liveZ P.hm_pos ω)
        ((Gtop.toVarRestr P.hm_pos ω).apply Φ.eval) = 1 := by
    intro ω
    have htv : Gtop.totalVars = Finset.univ := by
      ext v
      simp only [SegFamily.totalVars, SegFamily.allActive, SegFamily.activeSet, Gtop,
        Finset.union_empty, Finset.mem_univ, iff_true, Finset.mem_biUnion, Finset.mem_image]
      have hnd : 0 < 2 * celsNumVars P.m d := by have := celsNumVars_pos P.hm_pos d; omega
      have hvlt : v.val < P.m * (2 * celsNumVars P.m d) := by
        have h1 : v.val < 2 * P.m * celsNumVars P.m d := (celsNumVars_succ P.m d) ▸ v.isLt
        linarith
      let ℓ : Fin P.m := ⟨v.val / (2 * celsNumVars P.m d), Nat.div_lt_of_lt_mul (by linarith)⟩
      let u : Fin (2 * celsNumVars P.m d) := ⟨v.val % (2 * celsNumVars P.m d), Nat.mod_lt _ hnd⟩
      refine ⟨ℓ, trivial, u, trivial, Fin.ext ?_⟩
      change (v.val / (2 * celsNumVars P.m d)) * (2 * celsNumVars P.m d) +
        v.val % (2 * celsNumVars P.m d) = v.val
      have := Nat.div_add_mod v.val (2 * celsNumVars P.m d); linarith
    have hrestr : Gtop.toVarRestr P.hm_pos ω = celsSampleToRestr P.m P.hm_pos (d + 1) ω := by
      funext v
      have hnd : 0 < 2 * celsNumVars P.m d := by have := celsNumVars_pos P.hm_pos d; omega
      have hvlt : v.val < P.m * (2 * celsNumVars P.m d) := by
        have h1 : v.val < 2 * P.m * celsNumVars P.m d := (celsNumVars_succ P.m d) ▸ v.isLt
        linarith
      let ℓ : Fin P.m := ⟨v.val / (2 * celsNumVars P.m d), Nat.div_lt_of_lt_mul (by linarith)⟩
      let u : Fin (2 * celsNumVars P.m d) := ⟨v.val % (2 * celsNumVars P.m d), Nat.mod_lt _ hnd⟩
      have hv_eq : celsTopSegEmb P.m d ℓ u = v := Fin.ext (by
        change (v.val / (2 * celsNumVars P.m d)) * (2 * celsNumVars P.m d) +
          v.val % (2 * celsNumVars P.m d) = v.val
        have := Nat.div_add_mod v.val (2 * celsNumVars P.m d); linarith)
      rw [← hv_eq]
      exact (Gtop.toVarRestr_emb P.hm_pos ω ℓ u).trans (celsSampleToRestr_succ_topSeg P.hm_pos d ω ℓ u).symm
    have hly : Gtop.liveY P.hm_pos ω = (celsSampleToRestr P.m P.hm_pos (d + 1) ω).ySet := by
      simp [SegFamily.liveY, htv, hrestr]
    have hlz : Gtop.liveZ P.hm_pos ω = (celsSampleToRestr P.m P.hm_pos (d + 1) ω).zSet := by
      simp [SegFamily.liveZ, htv, hrestr]
    rw [hly, hlz, hrestr, hΦeval, heval]
    exact (celsPoly_restr_full_rank F P.hm_pos (d + 1) ω).2.2
  have hlt1 := celsThresh_lt_one P (by omega : 1 ≤ d + 1) (by omega : d < d + 1)
  have hp1 : (multiSegProbSpace P.hm_pos d P.m).probOfEvent
      (fun ω => celsThresh P (d + 1) d ≤
        relrk (Gtop.liveY P.hm_pos ω) (Gtop.liveZ P.hm_pos ω)
          ((Gtop.toVarRestr P.hm_pos ω).apply Φ.eval)) = 1 := by
    unfold FinProbSpace.probOfEvent
    have hfilt : (Finset.univ.filter fun ω : Fin P.m → SegSample P.m d =>
        celsThresh P (d + 1) d ≤ relrk (Gtop.liveY P.hm_pos ω) (Gtop.liveZ P.hm_pos ω)
          ((Gtop.toVarRestr P.hm_pos ω).apply Φ.eval)) = Finset.univ := by
      ext ω; simp [hall_one ω, le_of_lt hlt1]
    rw [hfilt]; exact (multiSegProbSpace P.hm_pos d P.m).sum_one
  linarith

/-- Explicit superpolynomial `CELSParams` witness for any target product depth `Δ ≥ 1` and
polynomial degree exponent `K : Nat`, certifying `(celsNumVars P.m Δ + 2) ^ K < exp(P.q / (2 * Δ)) / 3`. -/
noncomputable def celsParamsWitness (Δ K : Nat) (hΔ : 1 ≤ Δ) :
    {P : CELSParams // P.Δmax = Δ ∧
      ((celsNumVars P.m Δ + 2 : Nat) : ℝ) ^ K < Real.exp (P.q / (2 * (Δ : ℝ))) / 3} := by
  let t : Nat := max 100 (820 * Δ ^ 2 * (K + 1))
  have ht100 : 100 ≤ t := le_max_left _ _
  have ht_big : 820 * Δ ^ 2 * (K + 1) ≤ t := le_max_right _ _
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  let q₀ : Nat := t ^ 2
  let k : Nat := q₀ ^ 10
  let m : Nat := k ^ 20
  have hq0_ge10 : 10 ≤ q₀ := by
    have : 100 ^ 2 ≤ t ^ 2 := Nat.pow_le_pow_left ht100 2; omega
  have hk_ge : 10 ^ 6 ≤ k := by
    have : 10 ^ 10 ≤ q₀ ^ 10 := Nat.pow_le_pow_left hq0_ge10 10; omega
  have hnum_le : celsNumVars m Δ + 2 ≤ q₀ ^ (203 * Δ) := by
    have h4q : 4 ≤ q₀ ^ 2 := by nlinarith
    have h2m : 2 * m ≤ q₀ ^ 202 := by
      have hm_eq : m = q₀ ^ 200 := by dsimp only [m, k]; ring
      rw [hm_eq]
      calc 2 * q₀ ^ 200 ≤ q₀ ^ 2 * q₀ ^ 200 := Nat.mul_le_mul_right _ (by omega)
        _ = q₀ ^ 202 := by ring
    have hpow : (2 * m) ^ Δ ≤ q₀ ^ (202 * Δ) := by
      calc (2 * m) ^ Δ ≤ (q₀ ^ 202) ^ Δ := Nat.pow_le_pow_left h2m Δ
        _ = q₀ ^ (202 * Δ) := by ring
    have h10 : 10 ≤ q₀ ^ Δ := le_trans hq0_ge10 (Nat.le_self_pow (by omega) q₀)
    have h8 : 8 * (2 * m) ^ Δ + 2 ≤ 10 * (2 * m) ^ Δ := by
      have : 1 ≤ (2 * m) ^ Δ := one_le_pow₀ (by
        have : 1 ≤ m := one_le_pow₀ (by omega); omega)
      omega
    calc celsNumVars m Δ + 2 = 8 * (2 * m) ^ Δ + 2 := rfl
      _ ≤ 10 * (2 * m) ^ Δ := h8
      _ ≤ q₀ ^ Δ * q₀ ^ (202 * Δ) := Nat.mul_le_mul h10 hpow
      _ = q₀ ^ (203 * Δ) := by rw [← pow_add]; congr 1; ring
  have hlog_q0 : Real.log (q₀ : ℝ) ≤ 2 * (t : ℝ) := by
    have hq0_r : (q₀ : ℝ) = (t : ℝ) ^ 2 := by exact_mod_cast (rfl : q₀ = t ^ 2)
    rw [hq0_r, Real.log_pow]
    have hlt := Real.log_le_sub_one_of_pos ht_pos
    push_cast; linarith
  have hlog_n : Real.log ((celsNumVars m Δ + 2 : Nat) : ℝ) ≤ (203 * (Δ : ℝ)) * (2 * (t : ℝ)) := by
    have hpos_n : (0 : ℝ) < ((celsNumVars m Δ + 2 : Nat) : ℝ) := by positivity
    have hle_r : ((celsNumVars m Δ + 2 : Nat) : ℝ) ≤ (q₀ : ℝ) ^ (203 * Δ) := by exact_mod_cast hnum_le
    calc Real.log ((celsNumVars m Δ + 2 : Nat) : ℝ)
        ≤ Real.log ((q₀ : ℝ) ^ (203 * Δ)) := Real.log_le_log hpos_n hle_r
      _ = ((203 * Δ : Nat) : ℝ) * Real.log (q₀ : ℝ) := Real.log_pow _ _
      _ ≤ (203 * (Δ : ℝ)) * (2 * (t : ℝ)) := by
          push_cast; exact mul_le_mul_of_nonneg_left hlog_q0 (by positivity)
  have hlog_cap : (3 * (q₀ : ℝ) + 2) * Real.log ((celsNumVars m Δ + 1 : Nat) : ℝ) + 2 * (q₀ : ℝ) ≤
      (k : ℝ) / 20000 := by
    have hlog1 : Real.log ((celsNumVars m Δ + 1 : Nat) : ℝ) ≤ Real.log ((celsNumVars m Δ + 2 : Nat) : ℝ) :=
      Real.log_le_log (by positivity) (by push_cast; linarith)
    have hΔ_le_t : (Δ : ℝ) ≤ (t : ℝ) := by
      have : Δ ≤ Δ ^ 2 := Nat.le_self_pow (by omega) Δ
      have : Δ ≤ t := by nlinarith
      exact_mod_cast this
    have ht_ge100 : (100 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht100
    have hq0_eq : (q₀ : ℝ) = (t : ℝ) ^ 2 := by exact_mod_cast (rfl : q₀ = t ^ 2)
    have hk_eq : (k : ℝ) = (t : ℝ) ^ 20 := by
      have : k = t ^ 20 := by dsimp only [k, q₀]; ring
      exact_mod_cast this
    have hlhs : (3 * (q₀ : ℝ) + 2) * Real.log ((celsNumVars m Δ + 1 : Nat) : ℝ) + 2 * (q₀ : ℝ) ≤
        2100 * (t : ℝ) ^ 4 := by
      have h1 : Real.log ((celsNumVars m Δ + 1 : Nat) : ℝ) ≤ 406 * (t : ℝ) ^ 2 := by nlinarith
      have h2 : 3 * (q₀ : ℝ) + 2 ≤ 4 * (t : ℝ) ^ 2 := by rw [hq0_eq]; nlinarith
      have h3 := mul_le_mul h2 h1 (Real.log_nonneg (by push_cast; linarith)) (by positivity)
      rw [hq0_eq] at h3 ⊢; nlinarith
    have hrhs : 2100 * (t : ℝ) ^ 4 ≤ (t : ℝ) ^ 20 / 20000 := by
      have hpow : (42000000 : ℝ) ≤ (t : ℝ) ^ 16 := by
        have hnat : 42000000 ≤ 100 ^ 16 := by norm_num
        have h16 : (100 : ℝ) ^ 16 ≤ (t : ℝ) ^ 16 := pow_le_pow_left₀ (by norm_num) ht_ge100 16
        have hnum : (42000000 : ℝ) ≤ (100 : ℝ) ^ 16 := by exact_mod_cast hnat
        linarith
      have := mul_le_mul_of_nonneg_right hpow (pow_nonneg (le_of_lt ht_pos) 4)
      have h20 : (t : ℝ) ^ 16 * (t : ℝ) ^ 4 = (t : ℝ) ^ 20 := by ring
      linarith
    rw [hk_eq]; linarith
  let P : CELSParams :=
    { m := m, k := k, q := (q₀ : ℝ), Δmax := Δ, hk_ge := hk_ge, hm_ge := le_refl _,
      hq_ge := by exact_mod_cast (show 1 ≤ q₀ by omega),
      hq_le := by exact_mod_cast (le_refl k),
      hΔmax_pos := hΔ, hlog_cap := hlog_cap }
  refine ⟨P, rfl, ?_⟩
  have hlog3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht_big_r : 820 * (Δ : ℝ) ^ 2 * ((K : ℝ) + 1) ≤ (t : ℝ) := by exact_mod_cast ht_big
  have hq0_eq : (q₀ : ℝ) = (t : ℝ) ^ 2 := by exact_mod_cast (rfl : q₀ = t ^ 2)
  have hexp_gt : (K : ℝ) * Real.log ((celsNumVars m Δ + 2 : Nat) : ℝ) + 2 < P.q / (2 * (Δ : ℝ)) := by
    change (K : ℝ) * Real.log ((celsNumVars m Δ + 2 : Nat) : ℝ) + 2 < (q₀ : ℝ) / (2 * (Δ : ℝ))
    rw [lt_div_iff₀ (by positivity), hq0_eq]
    have hK_le : (K : ℝ) * Real.log ((celsNumVars m Δ + 2 : Nat) : ℝ) ≤
        (K : ℝ) * ((203 * (Δ : ℝ)) * (2 * (t : ℝ))) :=
      mul_le_mul_of_nonneg_left hlog_n (Nat.cast_nonneg K)
    have h1 : ((K : ℝ) * Real.log ((celsNumVars m Δ + 2 : Nat) : ℝ) + 2) * (2 * (Δ : ℝ)) ≤
        (812 * (Δ : ℝ) ^ 2 * (K : ℝ)) * (t : ℝ) + 4 * (Δ : ℝ) := by nlinarith
    have ht_ge100 : (100 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht100
    have hΔ1 : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
    nlinarith
  have hpos_n : (0 : ℝ) < ((celsNumVars m Δ + 2 : Nat) : ℝ) := by positivity
  have hpow_eq : ((celsNumVars m Δ + 2 : Nat) : ℝ) ^ K =
      Real.exp ((K : ℝ) * Real.log ((celsNumVars m Δ + 2 : Nat) : ℝ)) := by
    rw [Real.exp_nat_mul, Real.exp_log hpos_n]
  have h3mul : 3 * ((celsNumVars m Δ + 2 : Nat) : ℝ) ^ K < Real.exp (P.q / (2 * (Δ : ℝ))) := by
    calc 3 * ((celsNumVars m Δ + 2 : Nat) : ℝ) ^ K
        ≤ Real.exp 2 * Real.exp ((K : ℝ) * Real.log ((celsNumVars m Δ + 2 : Nat) : ℝ)) := by
          rw [hpow_eq]; exact mul_le_mul_of_nonneg_right hlog3 (Real.exp_nonneg _)
      _ = Real.exp ((K : ℝ) * Real.log ((celsNumVars m Δ + 2 : Nat) : ℝ) + 2) := by
          rw [← Real.exp_add]; congr 1; ring
      _ < Real.exp (P.q / (2 * (Δ : ℝ))) := Real.exp_lt_exp.mpr hexp_gt
  linarith

/-- **Superconstant Product-Depth Hierarchy (`CELS '18` Corollary 14):**
for every field `F`:
1. **(Quantitative `CELSParams` Separation):** for any `P : CELSParams` and `Δ ≥ 1`,
   `celsPoly F P.m Δ` is computed by a syntactically multilinear circuit of product depth `Δ + 1`
   and linear size `≤ 6 * celsNumVars P.m Δ`, while every product-depth `≤ Δ` circuit computing it
   has size `> exp(P.q / (2 * Δ)) / 3`;
2. **(Superpolynomial Separation for Every `(Δ, K)`):** for every `Δ ≥ 1` and `K : Nat`, there is
   an explicit branching parameter `m ≥ 1` separating linear-size `≤ 6 * n_Δ` at product depth
   `Δ + 1` from superpolynomial size `> (n_Δ + 2) ^ K` at product depth `Δ`. -/
theorem cels_cor14 (F : Type) [Field F] :
    (∀ (P : CELSParams) (Δ : Nat), 1 ≤ Δ →
      (∃ C_ub : MultilinAC0Circuit F (celsNumVars P.m Δ),
        C_ub.eval = celsPoly F P.m Δ ∧
        C_ub.prodDepth C_ub.output = Δ + 1 ∧
        C_ub.depth C_ub.output = 2 * Δ + 1 ∧
        C_ub.size ≤ 6 * celsNumVars P.m Δ) ∧
      (∀ C_lb : MultilinAC0Circuit F (celsNumVars P.m Δ),
        C_lb.prodDepth C_lb.output ≤ Δ → C_lb.eval = celsPoly F P.m Δ →
        Real.exp (P.q / (2 * (Δ : ℝ))) / 3 < (C_lb.size : ℝ))) ∧
    (∀ (Δ K : Nat), 1 ≤ Δ →
      ∃ m : Nat, 1 ≤ m ∧
        (∃ C_ub : MultilinAC0Circuit F (celsNumVars m Δ),
          C_ub.eval = celsPoly F m Δ ∧
          C_ub.prodDepth C_ub.output = Δ + 1 ∧
          C_ub.size ≤ 6 * celsNumVars m Δ) ∧
        (∀ C_lb : MultilinAC0Circuit F (celsNumVars m Δ),
          C_lb.prodDepth C_lb.output ≤ Δ → C_lb.eval = celsPoly F m Δ →
          (celsNumVars m Δ + 2) ^ K < C_lb.size)) := by
  refine ⟨fun P Δ hΔ => ?_, fun Δ K hΔ => ?_⟩
  · obtain ⟨C_ub, he, _, hpd, hd, hsz⟩ := celsPoly_linear_size_circuit F P.hm_pos Δ hΔ
    exact ⟨⟨C_ub, he, hpd, hd, by omega⟩, fun C_lb hpd' he' => cels_thm13 P hΔ C_lb hpd' he'⟩
  · obtain ⟨P, _, hsep⟩ := celsParamsWitness Δ K hΔ
    obtain ⟨C_ub, he, _, hpd, _, hsz⟩ := celsPoly_linear_size_circuit F P.hm_pos Δ hΔ
    refine ⟨P.m, P.hm_pos, ⟨C_ub, he, hpd, by omega⟩, fun C_lb hpd' he' => ?_⟩
    have hlb := cels_thm13 P hΔ C_lb hpd' he'
    have hlt_r : ((celsNumVars P.m Δ + 2 : Nat) : ℝ) ^ K < (C_lb.size : ℝ) := lt_trans hsep hlb
    exact_mod_cast hlt_r

/-- Odd-depth target polynomial `celsOddPoly F m Δ' := celsPoly(X₀) + celsPoly(X₁)` on two disjoint
`celsNumVars m Δ'`-variable copies (`CELS '18` Corollary 15 odd case). -/
noncomputable def celsOddPoly (F : Type) [CommSemiring F] (m Δ' : Nat) :
    MvPolynomial (Fin (2 * celsNumVars m Δ')) F :=
  MvPolynomial.rename (segHalfEmb m Δ' 0) (celsPoly F m Δ') +
  MvPolynomial.rename (segHalfEmb m Δ' 1) (celsPoly F m Δ')

/-- Product-gate indicator on `AC0Gate R n numGates`. -/
def ac0GateIsProd {R : Type} {n m : Nat} : AC0Gate R n m → Bool
  | .prod _ _ => true
  | _ => false

/-- Strict `Σ`/`Π` alternation on a `MultilinAC0Circuit`: `.sum` children are non-`.sum` (from
`valid`) and `.prod` children are non-`.prod` (matching `CELS '18` alternating circuits). -/
def ac0IsStrictlyAlternating {R : Type} [CommSemiring R] {n : Nat}
    (C : MultilinAC0Circuit R n) : Prop :=
  ∀ g : Fin C.numGates, match C.gates g with
    | .prod _ fs => ∀ u ∈ fs, ac0GateIsProd (C.gates u) = false
    | _ => True

/-- Strip empty `.prod c []` gates into `.const c` (shrinking their syntactic variable set to `∅`)
and re-annotate `prodDepth` to `depth / 2` on `.sum` gates and `(depth + 1) / 2` on non-empty
`.prod` gates, preserving `size`, `depth`, and `eval`. -/
private def ac0WithOptProdDepth {R : Type} [CommSemiring R] {n : Nat}
    (C : MultilinAC0Circuit R n) (halt : ac0IsStrictlyAlternating C) : MultilinAC0Circuit R n where
  numGates := C.numGates
  gates g := match C.gates g with
    | .prod c [] => .const c
    | g' => g'
  output := C.output
  vars g := match C.gates g with
    | .prod _ [] => ∅
    | _ => C.vars g
  depth := C.depth
  prodDepth g := match C.gates g with
    | .const _ => 0
    | .var _ => 0
    | .sum _ => C.depth g / 2
    | .prod _ [] => 0
    | .prod _ (_ :: _) => (C.depth g + 1) / 2
  valid g := by
    have hv := C.valid g
    have ha := halt g
    have hvars_sub : ∀ u : Fin C.numGates,
        (match C.gates u with | .prod _ [] => (∅ : Finset (Fin n)) | _ => C.vars u) ⊆ C.vars u := by
      intro u; cases C.gates u with
      | prod _ fs => cases fs <;> simp
      | _ => exact Finset.Subset.refl _
    cases hg : C.gates g with
    | const c => rw [hg] at hv; exact hv
    | var i => rw [hg] at hv; exact hv
    | sum ts =>
        rw [hg] at hv
        intro p hp
        obtain ⟨hdp, _, hvp, hns⟩ := hv p hp
        refine ⟨hdp, ?_, (hvars_sub p.2).trans hvp, ?_⟩
        · dsimp only
          cases hgp : C.gates p.2 with
          | const _ => dsimp only; omega
          | var _ => dsimp only; omega
          | sum _ => rw [hgp] at hns; simp [AC0Gate.isSum] at hns
          | prod _ fs => cases fs <;> (dsimp only; omega)
        · cases hgp : C.gates p.2 with
          | prod _ fs => cases fs <;> rfl
          | const _ => rfl
          | var _ => rfl
          | sum _ => rw [hgp] at hns; simp [AC0Gate.isSum] at hns
    | prod c fs =>
        rw [hg] at hv ha
        cases fs with
        | nil => rfl
        | cons u₀ tl =>
            refine ⟨?_, ?_, fun u hu => ?_⟩
            · dsimp only
              have := (hv.2.2 u₀ List.mem_cons_self).1; omega
            · have hpw := hv.2.1
              have haux : ∀ ls : List (Fin C.numGates),
                  (ls.map C.vars).Pairwise Disjoint →
                  (ls.map fun u => match C.gates u with
                    | .prod _ [] => (∅ : Finset (Fin n)) | _ => C.vars u).Pairwise Disjoint := by
                intro ls; induction ls with
                | nil => intro _; simp
                | cons a t ih =>
                    intro hp; obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hp
                    refine List.pairwise_cons.mpr ⟨fun V hV => ?_, ih h2⟩
                    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hV
                    exact (h1 (C.vars b) (List.mem_map.mpr ⟨b, hb, rfl⟩)).mono (hvars_sub a) (hvars_sub b)
              exact haux (u₀ :: tl) hpw
            · obtain ⟨hdu, _, hvu⟩ := hv.2.2 u hu
              have hnp := ha u hu
              refine ⟨hdu, ?_, (hvars_sub u).trans hvu⟩
              dsimp only
              cases hgu : C.gates u with
              | const _ => dsimp only; omega
              | var _ => dsimp only; omega
              | sum _ => dsimp only; omega
              | prod _ _ => rw [hgu] at hnp; simp [ac0GateIsProd] at hnp

private theorem ac0WithOptProdDepth_size {R : Type} [CommSemiring R] {n : Nat}
    (C : MultilinAC0Circuit R n) (halt : ac0IsStrictlyAlternating C) :
    (ac0WithOptProdDepth C halt).size = C.size := by
  unfold MultilinAC0Circuit.size
  refine Finset.sum_congr rfl fun g _ => ?_
  dsimp only [ac0WithOptProdDepth]
  cases C.gates g with
  | prod _ fs => cases fs <;> rfl
  | _ => rfl

private theorem ac0WithOptProdDepth_evalGate {R : Type} [CommSemiring R] {n : Nat}
    (C : MultilinAC0Circuit R n) (halt : ac0IsStrictlyAlternating C) :
    ∀ g : Fin C.numGates, (ac0WithOptProdDepth C halt).evalGate g = C.evalGate g := by
  intro g
  suffices h : ∀ k (g : Fin C.numGates), C.depth g ≤ k →
      (ac0WithOptProdDepth C halt).evalGate g = C.evalGate g from h (C.depth g) g (le_refl _)
  intro k; induction k with
  | zero =>
      intro g hdg
      have hv := C.valid g
      cases hg : C.gates g with
      | const c =>
          have hg' : (ac0WithOptProdDepth C halt).gates g = .const c := by
            dsimp only [ac0WithOptProdDepth]; rw [hg]
          rw [C.evalGate_const hg, (ac0WithOptProdDepth C halt).evalGate_const hg']
      | var i =>
          have hg' : (ac0WithOptProdDepth C halt).gates g = .var i := by
            dsimp only [ac0WithOptProdDepth]; rw [hg]
          rw [C.evalGate_var hg, (ac0WithOptProdDepth C halt).evalGate_var hg']
      | sum ts =>
          rw [hg] at hv
          cases ts with
          | nil =>
              have hg' : (ac0WithOptProdDepth C halt).gates g = .sum [] := by
                dsimp only [ac0WithOptProdDepth]; rw [hg]
              rw [C.evalGate_sum hg, (ac0WithOptProdDepth C halt).evalGate_sum hg']; simp
          | cons p _ => have := (hv p List.mem_cons_self).1; omega
      | prod c fs =>
          rw [hg] at hv
          cases fs with
          | nil =>
              have hg' : (ac0WithOptProdDepth C halt).gates g = .const c := by
                dsimp only [ac0WithOptProdDepth]; rw [hg]
              rw [C.evalGate_prod hg, (ac0WithOptProdDepth C halt).evalGate_const hg']
              simp
          | cons u _ => have := (hv.2.2 u List.mem_cons_self).1; omega
  | succ k ih =>
      intro g hdg
      have hv := C.valid g
      cases hg : C.gates g with
      | const c =>
          have hg' : (ac0WithOptProdDepth C halt).gates g = .const c := by
            dsimp only [ac0WithOptProdDepth]; rw [hg]
          rw [C.evalGate_const hg, (ac0WithOptProdDepth C halt).evalGate_const hg']
      | var i =>
          have hg' : (ac0WithOptProdDepth C halt).gates g = .var i := by
            dsimp only [ac0WithOptProdDepth]; rw [hg]
          rw [C.evalGate_var hg, (ac0WithOptProdDepth C halt).evalGate_var hg']
      | sum ts =>
          rw [hg] at hv
          have hg' : (ac0WithOptProdDepth C halt).gates g = .sum ts := by
            dsimp only [ac0WithOptProdDepth]; rw [hg]
          rw [C.evalGate_sum hg, (ac0WithOptProdDepth C halt).evalGate_sum hg']
          congr 1; refine List.map_congr_left fun p hp => ?_
          rw [ih p.2 (by have := (hv p hp).1; omega)]
      | prod c fs =>
          rw [hg] at hv
          cases fs with
          | nil =>
              have hg' : (ac0WithOptProdDepth C halt).gates g = .const c := by
                dsimp only [ac0WithOptProdDepth]; rw [hg]
              rw [C.evalGate_prod hg, (ac0WithOptProdDepth C halt).evalGate_const hg']
              simp
          | cons u₀ tl =>
              have hg' : (ac0WithOptProdDepth C halt).gates g = .prod c (u₀ :: tl) := by
                dsimp only [ac0WithOptProdDepth]; rw [hg]
              rw [C.evalGate_prod hg, (ac0WithOptProdDepth C halt).evalGate_prod hg']
              congr 2; refine List.map_congr_left fun u hu => ?_
              exact ih u (by have := (hv.2.2 u hu).1; omega)

/-- Product of polynomials on disjoint variable sets preserves nonzero coefficients at `μ + ν`. -/
private theorem disjoint_mul_coeff_ne_zero {F : Type} [Field F] {n : Nat}
    {V₁ V₂ : Finset (Fin n)} (hdisj : Disjoint V₁ V₂)
    {P Q : MvPolynomial (Fin n) F} (hP : DependsOnlyOn P V₁) (hQ : DependsOnlyOn Q V₂)
    {μ ν : Fin n →₀ Nat} (hμ : μ ∈ P.support) (hν : ν ∈ Q.support) :
    (P * Q).coeff (μ + ν) ≠ 0 := by
  have hcoeff : (P * Q).coeff (μ + ν) = P.coeff μ * Q.coeff ν := by
    rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_single_of_mem (μ, ν) (Finset.mem_antidiagonal.mpr rfl) ?_
    intro p hp hne
    by_cases h1 : P.coeff p.1 = 0
    · rw [h1, zero_mul]
    · by_cases h2 : Q.coeff p.2 = 0
      · rw [h2, mul_zero]
      · exfalso; apply hne
        have hp1 : p.1 ∈ P.support := MvPolynomial.mem_support_iff.mpr h1
        have hp2 : p.2 ∈ Q.support := MvPolynomial.mem_support_iff.mpr h2
        have hsum : p.1 + p.2 = μ + ν := Finset.mem_antidiagonal.mp hp
        have h1eq : p.1 = μ := by
          ext v
          have hv := congrArg (fun f : Fin n →₀ Nat => f v) hsum
          simp only [Finsupp.coe_add, Pi.add_apply] at hv
          by_cases hv1 : v ∈ V₁
          · have h2z : p.2 v = 0 := by by_contra h0; exact Finset.disjoint_left.mp hdisj hv1 (hQ p.2 hp2 v h0)
            have hνz : ν v = 0 := by by_contra h0; exact Finset.disjoint_left.mp hdisj hv1 (hQ ν hν v h0)
            omega
          · have h1z : p.1 v = 0 := by by_contra h0; exact hv1 (hP p.1 hp1 v h0)
            have hμz : μ v = 0 := by by_contra h0; exact hv1 (hP μ hμ v h0)
            omega
        have h2eq : p.2 = ν := by
          ext v
          have hv := congrArg (fun f : Fin n →₀ Nat => f v) hsum
          have hv1 := congrArg (fun f : Fin n →₀ Nat => f v) h1eq
          simp only [Finsupp.coe_add, Pi.add_apply] at hv; omega
        exact Prod.ext h1eq h2eq
  rw [hcoeff]
  exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hμ) (MvPolynomial.mem_support_iff.mp hν)

private theorem mem_support_mapDomain_exists {α β : Type} [DecidableEq β]
    {f : α → β} {μ : α →₀ Nat} {v : β} (hv : v ∈ (Finsupp.mapDomain f μ).support) :
    ∃ x ∈ μ.support, f x = v := by
  by_contra hnone; push Not at hnone
  have h0 : Finsupp.mapDomain f μ v = 0 := by
    rw [Finsupp.mapDomain, Finsupp.sum, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finsupp.single_apply]
    exact ite_eq_right_iff.mpr fun h => absurd h (hnone x hx)
  exact Finsupp.mem_support_iff.mp hv h0

/-- **Disjoint-Variable Irreducibility of `celsOddPoly`:**
over every field `F`, `celsOddPoly F m Δ' = celsPoly(X₀) + celsPoly(X₁)` cannot factor as `P * Q`
with `DependsOnlyOn P V₁`, `DependsOnlyOn Q V₂`, `Disjoint V₁ V₂`, and both `P` and `Q` non-constant. -/
theorem celsOddPoly_disjoint_irreducible {F : Type} [Field F] {m Δ' : Nat} (hm : 1 ≤ m)
    {V₁ V₂ : Finset (Fin (2 * celsNumVars m Δ'))} (hdisj : Disjoint V₁ V₂)
    {P Q : MvPolynomial (Fin (2 * celsNumVars m Δ')) F}
    (hP : DependsOnlyOn P V₁) (hQ : DependsOnlyOn Q V₂)
    (heq : P * Q = celsOddPoly F m Δ') :
    (∀ μ ∈ P.support, μ = 0) ∨ (∀ ν ∈ Q.support, ν = 0) := by
  classical
  have hmul_ne : ∀ μ ∈ P.support, ∀ ν ∈ Q.support, (P * Q).coeff (μ + ν) ≠ 0 :=
    fun μ hμ ν hν => disjoint_mul_coeff_ne_zero hdisj hP hQ hμ hν
  let H0 : Finset (Fin (2 * celsNumVars m Δ')) := Finset.univ.image (segHalfEmb m Δ' 0)
  let H1 : Finset (Fin (2 * celsNumVars m Δ')) := Finset.univ.image (segHalfEmb m Δ' 1)
  have hHdisj : Disjoint H0 H1 := segHalfEmb_disjoint (by decide : (0 : Fin 2) ≠ 1)
  have hcels_ne0 : celsPoly F m Δ' ≠ 0 := by
    intro h0
    have hex_ω : ∃ ω₀ : CELSRestrSample m Δ', True := by
      cases Δ' with
      | zero => exact ⟨(), trivial⟩
      | succ d => exact ⟨fun _ => .inr (.inr (⟨0, celsNumVars_pos hm d⟩, ⟨0, celsNumVars_pos hm d⟩)), trivial⟩
    obtain ⟨ω₀, _⟩ := hex_ω
    have hfull := (celsPoly_restr_full_rank F hm Δ' ω₀).2.2
    rw [h0, map_zero] at hfull
    unfold relrk at hfull
    have hm0 : partMatrix (celsSampleToRestr m hm Δ' ω₀).ySet (celsSampleToRestr m hm Δ' ω₀).zSet
        (0 : MvPolynomial (Fin (celsNumVars m Δ')) F) = 0 := by ext r col; simp [partMatrix]
    rw [hm0] at hfull; simp at hfull
  have hcels_const0 : (celsPoly F m Δ').coeff 0 = 0 := by
    have h0 := celsPoly_aeval_zero F hm Δ'
    have hcoeff0 : ∀ R : MvPolynomial (Fin (celsNumVars m Δ')) F,
        (MvPolynomial.aeval (fun _ : Fin (celsNumVars m Δ') =>
          (0 : MvPolynomial (Fin (celsNumVars m Δ')) F)) R).coeff 0 =
          R.coeff 0 := by
      intro R
      conv_lhs => rw [MvPolynomial.as_sum R, map_sum, MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro μ _ hμ0
        rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
        obtain ⟨v₀, hv₀⟩ := Finsupp.support_nonempty_iff.mpr hμ0
        have hz : (μ.prod fun _ e => (0 : MvPolynomial (Fin (celsNumVars m Δ')) F) ^ e) = 0 := by
          unfold Finsupp.prod
          exact Finset.prod_eq_zero hv₀ (zero_pow (Finsupp.mem_support_iff.mp hv₀))
        rw [hz, mul_zero]; rfl
      · intro h0n; rw [MvPolynomial.notMem_support_iff.mp h0n]; simp
    have hc := hcoeff0 (celsPoly F m Δ')
    rw [h0] at hc; exact hc.symm
  have hodd_mon : ∀ γ ∈ (celsOddPoly F m Δ').support, γ ≠ 0 ∧ (γ.support ⊆ H0 ∨ γ.support ⊆ H1) := by
    intro γ hγ
    have hne0 := MvPolynomial.mem_support_iff.mp hγ
    unfold celsOddPoly at hne0
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hne0
    have hcase : ∀ (b : Fin 2) (Hb : Finset (Fin (2 * celsNumVars m Δ'))),
        Hb = Finset.univ.image (segHalfEmb m Δ' b) →
        (MvPolynomial.rename (segHalfEmb m Δ' b) (celsPoly F m Δ')).coeff γ ≠ 0 →
        γ ≠ 0 ∧ γ.support ⊆ Hb := by
      intro b Hb hHb hc
      have hex : ∃ μ₀ : Fin (celsNumVars m Δ') →₀ Nat,
          Finsupp.mapDomain (segHalfEmb m Δ' b) μ₀ = γ ∧ (celsPoly F m Δ').coeff μ₀ ≠ 0 := by
        by_contra hnone; push Not at hnone
        apply hc
        rw [MvPolynomial.coeff_rename_eq_zero]
        intro μ₀ hmap
        exact hnone μ₀ hmap
      obtain ⟨μ₀, hmap, hc0⟩ := hex
      have hμ0_ne : μ₀ ≠ 0 := fun h => hc0 (h ▸ hcels_const0)
      refine ⟨fun hγ0 => hμ0_ne ?_, fun v hv => ?_⟩
      · have h0m : Finsupp.mapDomain (segHalfEmb m Δ' b) μ₀ = Finsupp.mapDomain (segHalfEmb m Δ' b) 0 := by
          rw [hmap, hγ0, Finsupp.mapDomain_zero]
        exact Finsupp.mapDomain_injective (segHalfEmb m Δ' b).injective h0m
      · rw [← hmap] at hv
        obtain ⟨x, _, rfl⟩ := mem_support_mapDomain_exists hv
        rw [hHb]; exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
    by_cases hc0 : (MvPolynomial.rename (segHalfEmb m Δ' 0) (celsPoly F m Δ')).coeff γ ≠ 0
    · obtain ⟨h1, h2⟩ := hcase 0 H0 rfl hc0; exact ⟨h1, Or.inl h2⟩
    · push Not at hc0; rw [hc0, zero_add] at hne0
      obtain ⟨h1, h2⟩ := hcase 1 H1 rfl hne0; exact ⟨h1, Or.inr h2⟩
  have hex_α : ∃ α ∈ (celsPoly F m Δ').support, α ≠ 0 := by
    have hne : (celsPoly F m Δ').support.Nonempty := MvPolynomial.support_nonempty.mpr hcels_ne0
    obtain ⟨α, hα⟩ := hne
    exact ⟨α, hα, fun h => (MvPolynomial.mem_support_iff.mp hα) (h ▸ hcels_const0)⟩
  obtain ⟨α, hα, hα0⟩ := hex_α
  let α₀ := Finsupp.mapDomain (segHalfEmb m Δ' 0) α
  let α₁ := Finsupp.mapDomain (segHalfEmb m Δ' 1) α
  have hα₀_supp : α₀ ∈ (P * Q).support := by
    rw [heq, MvPolynomial.mem_support_iff]; unfold celsOddPoly
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    have hc0 : (MvPolynomial.rename (segHalfEmb m Δ' 0) (celsPoly F m Δ')).coeff α₀ = (celsPoly F m Δ').coeff α :=
      MvPolynomial.coeff_rename_mapDomain _ (segHalfEmb m Δ' 0).injective _ _
    have hc1 : (MvPolynomial.rename (segHalfEmb m Δ' 1) (celsPoly F m Δ')).coeff α₀ = 0 := by
      rw [MvPolynomial.coeff_rename_eq_zero]
      intro μ hmap
      exfalso
      obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.mpr hα0
      have hmem0 : segHalfEmb m Δ' 0 x ∈ α₀.support := by
        rw [Finsupp.mem_support_iff]; dsimp only [α₀]
        have hval : Finsupp.mapDomain (segHalfEmb m Δ' 0) α (segHalfEmb m Δ' 0 x) = α x := by
          rw [Finsupp.mapDomain, Finsupp.sum, Finsupp.finsetSum_apply, Finset.sum_eq_single x]
          · simp
          · intro y _ hne; rw [Finsupp.single_apply]
            exact ite_eq_right_iff.mpr fun h => absurd ((segHalfEmb m Δ' 0).injective h) hne
          · intro h; exact absurd hx h
        rw [hval]; exact Finsupp.mem_support_iff.mp hx
      rw [← hmap] at hmem0
      obtain ⟨y, _, hy⟩ := mem_support_mapDomain_exists hmem0
      exact Finset.disjoint_left.mp hHdisj (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩)
        (Finset.mem_image.mpr ⟨y, Finset.mem_univ _, hy⟩)
    rw [hc0, hc1, add_zero]; exact MvPolynomial.mem_support_iff.mp hα
  have hα₁_supp : α₁ ∈ (P * Q).support := by
    rw [heq, MvPolynomial.mem_support_iff]; unfold celsOddPoly
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    have hc1 : (MvPolynomial.rename (segHalfEmb m Δ' 1) (celsPoly F m Δ')).coeff α₁ = (celsPoly F m Δ').coeff α :=
      MvPolynomial.coeff_rename_mapDomain _ (segHalfEmb m Δ' 1).injective _ _
    have hc0 : (MvPolynomial.rename (segHalfEmb m Δ' 0) (celsPoly F m Δ')).coeff α₁ = 0 := by
      rw [MvPolynomial.coeff_rename_eq_zero]
      intro μ hmap
      exfalso
      obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.mpr hα0
      have hmem1 : segHalfEmb m Δ' 1 x ∈ α₁.support := by
        rw [Finsupp.mem_support_iff]; dsimp only [α₁]
        have hval : Finsupp.mapDomain (segHalfEmb m Δ' 1) α (segHalfEmb m Δ' 1 x) = α x := by
          rw [Finsupp.mapDomain, Finsupp.sum, Finsupp.finsetSum_apply, Finset.sum_eq_single x]
          · simp
          · intro y _ hne; rw [Finsupp.single_apply]
            exact ite_eq_right_iff.mpr fun h => absurd ((segHalfEmb m Δ' 1).injective h) hne
          · intro h; exact absurd hx h
        rw [hval]; exact Finsupp.mem_support_iff.mp hx
      rw [← hmap] at hmem1
      obtain ⟨y, _, hy⟩ := mem_support_mapDomain_exists hmem1
      exact Finset.disjoint_left.mp hHdisj (Finset.mem_image.mpr ⟨y, Finset.mem_univ _, hy⟩)
        (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩)
    rw [hc0, hc1, zero_add]; exact MvPolynomial.mem_support_iff.mp hα
  by_contra hboth; push Not at hboth
  obtain ⟨⟨μ₁, hμ₁, hμ₁_ne⟩, ⟨ν₁, hν₁, hν₁_ne⟩⟩ := hboth
  have hsupp_le_add : ∀ x y : Fin (2 * celsNumVars m Δ') →₀ Nat, x.support ⊆ (x + y).support := by
    intro x y v hv; rw [Finsupp.mem_support_iff] at hv ⊢; simp only [Finsupp.coe_add, Pi.add_apply]; omega
  have hsupp_le_add_r : ∀ x y : Fin (2 * celsNumVars m Δ') →₀ Nat, y.support ⊆ (x + y).support := by
    intro x y; rw [add_comm]; exact hsupp_le_add y x
  have hsame_half : ∀ a ∈ P.support, a ≠ 0 → ∀ b ∈ Q.support, b ≠ 0 →
      (a.support ⊆ H0 ∧ b.support ⊆ H0) ∨ (a.support ⊆ H1 ∧ b.support ⊆ H1) := by
    intro a ha _ b hb _
    have hmem : a + b ∈ (celsOddPoly F m Δ').support :=
      heq ▸ MvPolynomial.mem_support_iff.mpr (hmul_ne a ha b hb)
    rcases (hodd_mon (a + b) hmem).2 with h0 | h1
    · exact Or.inl ⟨(hsupp_le_add a b).trans h0, (hsupp_le_add_r a b).trans h0⟩
    · exact Or.inr ⟨(hsupp_le_add a b).trans h1, (hsupp_le_add_r a b).trans h1⟩
  have hex_pq : ∀ γ ∈ (P * Q).support, ∃ p ∈ P.support, ∃ q ∈ Q.support, p + q = γ := by
    intro γ hγ
    have hc := MvPolynomial.mem_support_iff.mp hγ
    rw [MvPolynomial.coeff_mul] at hc
    obtain ⟨⟨p, q⟩, hpq, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    exact ⟨p, MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne),
      q, MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne), Finset.mem_antidiagonal.mp hpq⟩
  obtain ⟨p₀, hp₀, q₀, hq₀, hpq₀⟩ := hex_pq α₀ hα₀_supp
  obtain ⟨p₁, hp₁, q₁, hq₁, hpq₁⟩ := hex_pq α₁ hα₁_supp
  have hnot_both : ∀ x : Fin (2 * celsNumVars m Δ') →₀ Nat, x ≠ 0 → x.support ⊆ H0 → x.support ⊆ H1 → False := by
    intro x hx h0 h1
    obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hx
    exact Finset.disjoint_left.mp hHdisj (h0 hv) (h1 hv)
  have hα₀_H0 : α₀.support ⊆ H0 := fun v hv => by
    obtain ⟨x, _, rfl⟩ := mem_support_mapDomain_exists hv
    exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
  have hα₁_H1 : α₁.support ⊆ H1 := fun v hv => by
    obtain ⟨x, _, rfl⟩ := mem_support_mapDomain_exists hv
    exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
  have hα₀_ne : α₀ ≠ 0 := fun h =>
    hα0 (Finsupp.mapDomain_injective (segHalfEmb m Δ' 0).injective (by simpa [α₀] using h))
  have hα₁_ne : α₁ ≠ 0 := fun h =>
    hα0 (Finsupp.mapDomain_injective (segHalfEmb m Δ' 1).injective (by simpa [α₁] using h))
  rcases hsame_half μ₁ hμ₁ hμ₁_ne ν₁ hν₁ hν₁_ne with ⟨hμ0, hν0⟩ | ⟨hμ1, hν1⟩
  · by_cases hp1 : p₁ = 0
    · have hq1_ne : q₁ ≠ 0 := by intro h; rw [hp1, h, add_zero] at hpq₁; exact hα₁_ne hpq₁.symm
      have hq1_H1 : q₁.support ⊆ H1 := by rw [← hpq₁] at hα₁_H1; exact (hsupp_le_add_r p₁ q₁).trans hα₁_H1
      rcases hsame_half μ₁ hμ₁ hμ₁_ne q₁ hq₁ hq1_ne with ⟨_, hq1_H0⟩ | ⟨hμ_H1, _⟩
      · exact hnot_both q₁ hq1_ne hq1_H0 hq1_H1
      · exact hnot_both μ₁ hμ₁_ne hμ0 hμ_H1
    · have hp1_H1 : p₁.support ⊆ H1 := by rw [← hpq₁] at hα₁_H1; exact (hsupp_le_add p₁ q₁).trans hα₁_H1
      rcases hsame_half p₁ hp₁ hp1 ν₁ hν₁ hν₁_ne with ⟨hp1_H0, _⟩ | ⟨_, hν_H1⟩
      · exact hnot_both p₁ hp1 hp1_H0 hp1_H1
      · exact hnot_both ν₁ hν₁_ne hν0 hν_H1
  · by_cases hp0 : p₀ = 0
    · have hq0_ne : q₀ ≠ 0 := by intro h; rw [hp0, h, add_zero] at hpq₀; exact hα₀_ne hpq₀.symm
      have hq0_H0 : q₀.support ⊆ H0 := by rw [← hpq₀] at hα₀_H0; exact (hsupp_le_add_r p₀ q₀).trans hα₀_H0
      rcases hsame_half μ₁ hμ₁ hμ₁_ne q₀ hq₀ hq0_ne with ⟨hμ_H0, _⟩ | ⟨_, hq0_H1⟩
      · exact hnot_both μ₁ hμ₁_ne hμ_H0 hμ1
      · exact hnot_both q₀ hq0_ne hq0_H0 hq0_H1
    · have hp0_H0 : p₀.support ⊆ H0 := by rw [← hpq₀] at hα₀_H0; exact (hsupp_le_add p₀ q₀).trans hα₀_H0
      rcases hsame_half p₀ hp₀ hp0 ν₁ hν₁ hν₁_ne with ⟨_, hν_H0⟩ | ⟨hp0_H1, _⟩
      · exact hnot_both ν₁ hν₁_ne hν_H0 hν1
      · exact hnot_both p₀ hp0 hp0_H0 hp0_H1

/-- Linear-size depth-`(2Δ' + 2)` circuit for `celsOddPoly F m Δ'`: two disjoint copies of the
`celsPoly_linear_size_circuit` summed at the top gate. -/
theorem celsOddPoly_linear_size_circuit (F : Type) [CommSemiring F] {m Δ' : Nat}
    (hm : 1 ≤ m) (hΔ' : 1 ≤ Δ') :
    ∃ C : MultilinAC0Circuit F (2 * celsNumVars m Δ'),
      C.eval = celsOddPoly F m Δ' ∧
      C.depth C.output = 2 * Δ' + 2 ∧
      C.size ≤ 6 * (2 * celsNumVars m Δ') := by
  obtain ⟨C, he, hns, hpd, hd, hsz⟩ := celsPoly_linear_size_circuit F hm Δ' hΔ'
  have hNpos : 0 < C.numGates := Nat.pos_of_ne_zero fun h => by
    have := C.output.isLt; omega
  let out0 : Fin (2 * C.numGates + 1) := ⟨C.output.val, by have := C.output.isLt; omega⟩
  let out1 : Fin (2 * C.numGates + 1) := ⟨C.numGates + C.output.val, by have := C.output.isLt; omega⟩
  let D : MultilinAC0Circuit F (2 * celsNumVars m Δ') :=
    { numGates := 2 * C.numGates + 1
      gates g :=
        if h0 : g.val < C.numGates then
          match C.gates ⟨g.val, h0⟩ with
          | .const c => .const c
          | .var x => .var (segHalfEmb m Δ' 0 x)
          | .sum ts => .sum (ts.map fun p => (p.1, ⟨p.2.val, by have := p.2.isLt; omega⟩))
          | .prod c fs => .prod c (fs.map fun u => ⟨u.val, by have := u.isLt; omega⟩)
        else if h1 : g.val < 2 * C.numGates then
          match C.gates ⟨g.val - C.numGates, by omega⟩ with
          | .const c => .const c
          | .var x => .var (segHalfEmb m Δ' 1 x)
          | .sum ts => .sum (ts.map fun p => (p.1, ⟨C.numGates + p.2.val, by have := p.2.isLt; omega⟩))
          | .prod c fs => .prod c (fs.map fun u => ⟨C.numGates + u.val, by have := u.isLt; omega⟩)
        else .sum [(1, out0), (1, out1)]
      output := ⟨2 * C.numGates, by omega⟩
      vars g :=
        if h0 : g.val < C.numGates then (C.vars ⟨g.val, h0⟩).image (segHalfEmb m Δ' 0)
        else if h1 : g.val < 2 * C.numGates then (C.vars ⟨g.val - C.numGates, by omega⟩).image (segHalfEmb m Δ' 1)
        else Finset.univ
      depth g :=
        if h0 : g.val < C.numGates then C.depth ⟨g.val, h0⟩
        else if h1 : g.val < 2 * C.numGates then C.depth ⟨g.val - C.numGates, by omega⟩
        else C.depth C.output + 1
      prodDepth g :=
        if h0 : g.val < C.numGates then C.prodDepth ⟨g.val, h0⟩
        else if h1 : g.val < 2 * C.numGates then C.prodDepth ⟨g.val - C.numGates, by omega⟩
        else C.prodDepth C.output
      valid g := by
        by_cases h0 : g.val < C.numGates
        · simp only [h0, ↓reduceDIte]
          have hv := C.valid ⟨g.val, h0⟩
          cases hg : C.gates ⟨g.val, h0⟩ with
          | const c => rw [hg] at hv; simp [hv]
          | var x => rw [hg] at hv; simp [hv]
          | sum ts =>
              rw [hg] at hv; intro p hp
              obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
              have hlt : q.2.val < C.numGates := q.2.isLt
              obtain ⟨h1, h2, h3, h4⟩ := hv q hq
              refine ⟨by simp [hlt, h1], by simp [hlt, h2], by simp [hlt]; exact Finset.image_subset_image h3, ?_⟩
              simp only [hlt, ↓reduceDIte]
              cases hq2 : C.gates q.2 with
              | sum _ => rw [hq2] at h4; simp [AC0Gate.isSum] at h4
              | const _ => rfl
              | var _ => rfl
              | prod _ _ => rfl
          | prod c fs =>
              rw [hg] at hv
              refine ⟨hv.1, ?_, fun u hu => ?_⟩
              · rw [List.map_map]
                have haux : ∀ ls : List (Fin C.numGates), (ls.map C.vars).Pairwise Disjoint →
                    (ls.map fun u => (C.vars u).image (segHalfEmb m Δ' 0)).Pairwise Disjoint := by
                  intro ls; induction ls with
                  | nil => intro _; simp
                  | cons a tl ih =>
                      intro hpw; obtain ⟨ha, htl⟩ := List.pairwise_cons.mp hpw
                      refine List.pairwise_cons.mpr ⟨fun V hV => ?_, ih htl⟩
                      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hV
                      have hdisj_ab := ha (C.vars b) (List.mem_map.mpr ⟨b, hb, rfl⟩)
                      rw [Finset.disjoint_left]; intro v hv1 hv2
                      obtain ⟨x1, hx1, rfl⟩ := Finset.mem_image.mp hv1
                      obtain ⟨x2, hx2, heq⟩ := Finset.mem_image.mp hv2
                      exact Finset.disjoint_left.mp hdisj_ab hx1 (((segHalfEmb m Δ' 0).injective heq) ▸ hx2)
                have hmap : (fs.map ((fun u : Fin (2 * C.numGates + 1) => if h : u.val < C.numGates then
                    (C.vars ⟨u.val, h⟩).image (segHalfEmb m Δ' 0)
                    else if _ : u.val < 2 * C.numGates then
                      (C.vars ⟨u.val - C.numGates, by omega⟩).image (segHalfEmb m Δ' 1)
                    else Finset.univ) ∘
                    fun u : Fin C.numGates =>
                      (⟨u.val, by have := u.isLt; omega⟩ : Fin (2 * C.numGates + 1)))) =
                    fs.map fun u => (C.vars u).image (segHalfEmb m Δ' 0) :=
                  List.map_congr_left fun u _ => by simp [u.isLt]
                rw [hmap]; exact haux fs hv.2.1
              · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hu
                obtain ⟨h1, h2, h3⟩ := hv.2.2 w hw
                exact ⟨by simp [w.isLt, h1], by simp [w.isLt, h2], by simp [w.isLt]; exact Finset.image_subset_image h3⟩
        · by_cases h1 : g.val < 2 * C.numGates
          · simp only [h0, h1, ↓reduceDIte]
            have hv := C.valid ⟨g.val - C.numGates, by omega⟩
            cases hg : C.gates ⟨g.val - C.numGates, by omega⟩ with
            | const c => rw [hg] at hv; simp [hv]
            | var x => rw [hg] at hv; simp [hv]
            | sum ts =>
                rw [hg] at hv; intro p hp
                obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
                have hge : ¬ C.numGates + q.2.val < C.numGates := by omega
                have hlt2 : C.numGates + q.2.val < 2 * C.numGates := by have := q.2.isLt; omega
                have hsub : (⟨C.numGates + q.2.val - C.numGates, by have := q.2.isLt; omega⟩ : Fin C.numGates) = q.2 :=
                  Fin.ext (by change C.numGates + q.2.val - C.numGates = q.2.val; omega)
                obtain ⟨hdq, hpq, hvq, hnq⟩ := hv q hq
                refine ⟨by simp [hge, hlt2, hdq], by simp [hge, hlt2, hpq],
                  by simp [hge, hlt2]; exact Finset.image_subset_image hvq, ?_⟩
                simp only [hge, hlt2, ↓reduceDIte, hsub]
                cases hq2 : C.gates q.2 with
                | sum _ => rw [hq2] at hnq; simp [AC0Gate.isSum] at hnq
                | const _ => rfl
                | var _ => rfl
                | prod _ _ => rfl
            | prod c fs =>
                rw [hg] at hv
                refine ⟨hv.1, ?_, fun u hu => ?_⟩
                · rw [List.map_map]
                  have haux : ∀ ls : List (Fin C.numGates), (ls.map C.vars).Pairwise Disjoint →
                      (ls.map fun u => (C.vars u).image (segHalfEmb m Δ' 1)).Pairwise Disjoint := by
                    intro ls; induction ls with
                    | nil => intro _; simp
                    | cons a tl ih =>
                        intro hpw; obtain ⟨ha, htl⟩ := List.pairwise_cons.mp hpw
                        refine List.pairwise_cons.mpr ⟨fun V hV => ?_, ih htl⟩
                        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hV
                        have hdisj_ab := ha (C.vars b) (List.mem_map.mpr ⟨b, hb, rfl⟩)
                        rw [Finset.disjoint_left]; intro v hv1 hv2
                        obtain ⟨x1, hx1, rfl⟩ := Finset.mem_image.mp hv1
                        obtain ⟨x2, hx2, heq⟩ := Finset.mem_image.mp hv2
                        exact Finset.disjoint_left.mp hdisj_ab hx1 (((segHalfEmb m Δ' 1).injective heq) ▸ hx2)
                  have hmap : (fs.map ((fun u : Fin (2 * C.numGates + 1) => if h : u.val < C.numGates then
                      (C.vars ⟨u.val, h⟩).image (segHalfEmb m Δ' 0)
                      else if _ : u.val < 2 * C.numGates then
                        (C.vars ⟨u.val - C.numGates, by omega⟩).image (segHalfEmb m Δ' 1)
                      else Finset.univ) ∘
                      fun u : Fin C.numGates =>
                        (⟨C.numGates + u.val, by have := u.isLt; omega⟩ : Fin (2 * C.numGates + 1)))) =
                      fs.map fun u => (C.vars u).image (segHalfEmb m Δ' 1) :=
                    List.map_congr_left fun u _ => by
                      have hge : ¬ C.numGates + u.val < C.numGates := by omega
                      have hlt2 : C.numGates + u.val < 2 * C.numGates := by have := u.isLt; omega
                      simp [hge, hlt2]
                  rw [hmap]; exact haux fs hv.2.1
                · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hu
                  have hge : ¬ C.numGates + w.val < C.numGates := by omega
                  have hlt2 : C.numGates + w.val < 2 * C.numGates := by have := w.isLt; omega
                  obtain ⟨hdw, hpw, hvw⟩ := hv.2.2 w hw
                  exact ⟨by simp [hge, hlt2, hdw], by simp [hge, hlt2, hpw],
                    by simp [hge, hlt2]; exact Finset.image_subset_image hvw⟩
          · simp only [h0, h1, ↓reduceDIte]
            intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl
            · have hlt : out0.val < C.numGates := C.output.isLt
              refine ⟨by simp [out0, hlt], by simp [out0, hlt], Finset.subset_univ _, ?_⟩
              simp only [out0, hlt, ↓reduceDIte]
              cases ho : C.gates C.output with
              | sum _ => rw [ho] at hns; simp [AC0Gate.isSum] at hns
              | const _ => rfl
              | var _ => rfl
              | prod _ _ => rfl
            · have hge : ¬ out1.val < C.numGates := by dsimp [out1]; omega
              have hlt2 : out1.val < 2 * C.numGates := by dsimp [out1]; have := C.output.isLt; omega
              have hsub : (⟨out1.val - C.numGates, by omega⟩ : Fin C.numGates) = C.output :=
                Fin.ext (by dsimp [out1]; omega)
              refine ⟨by simp [hge, hlt2, hsub], by simp [hge, hlt2, hsub], Finset.subset_univ _, ?_⟩
              simp only [hge, hlt2, ↓reduceDIte, hsub]
              cases ho : C.gates C.output with
              | sum _ => rw [ho] at hns; simp [AC0Gate.isSum] at hns
              | const _ => rfl
              | var _ => rfl
              | prod _ _ => rfl }
  -- Evaluate both copies by induction on `C.depth u`
  have heval_copies : ∀ k (u : Fin C.numGates), C.depth u ≤ k →
      D.evalGate ⟨u.val, by change u.val < 2 * C.numGates + 1; have := u.isLt; omega⟩ =
        MvPolynomial.rename (segHalfEmb m Δ' 0) (C.evalGate u) ∧
      D.evalGate ⟨C.numGates + u.val, by change C.numGates + u.val < 2 * C.numGates + 1; have := u.isLt; omega⟩ =
        MvPolynomial.rename (segHalfEmb m Δ' 1) (C.evalGate u) := by
    intro k; induction k with
    | zero =>
        intro u hdu
        have hv := C.valid u
        have hlt0 : u.val < C.numGates := u.isLt
        have hge1 : ¬ C.numGates + u.val < C.numGates := by omega
        have hlt1 : C.numGates + u.val < 2 * C.numGates := by omega
        have hsub : (⟨C.numGates + u.val - C.numGates, by omega⟩ : Fin C.numGates) = u :=
          Fin.ext (by change C.numGates + u.val - C.numGates = u.val; omega)
        let u0 : Fin D.numGates := ⟨u.val, by change u.val < 2 * C.numGates + 1; omega⟩
        let u1 : Fin D.numGates := ⟨C.numGates + u.val, by change C.numGates + u.val < 2 * C.numGates + 1; omega⟩
        cases hu : C.gates u with
        | const c =>
            have hg0 : D.gates u0 = .const c := by simp only [D, u0, hlt0, ↓reduceDIte, hu]
            have hg1 : D.gates u1 = .const c := by simp only [D, u1, hge1, hlt1, ↓reduceDIte, hsub, hu]
            rw [C.evalGate_const hu, D.evalGate_const hg0, D.evalGate_const hg1,
              MvPolynomial.rename_C, MvPolynomial.rename_C]
            exact ⟨rfl, rfl⟩
        | var x =>
            have hg0 : D.gates u0 = .var (segHalfEmb m Δ' 0 x) := by simp only [D, u0, hlt0, ↓reduceDIte, hu]
            have hg1 : D.gates u1 = .var (segHalfEmb m Δ' 1 x) := by
              simp only [D, u1, hge1, hlt1, ↓reduceDIte, hsub, hu]
            rw [C.evalGate_var hu, D.evalGate_var hg0, D.evalGate_var hg1,
              MvPolynomial.rename_X, MvPolynomial.rename_X]
            exact ⟨rfl, rfl⟩
        | sum ts =>
            rw [hu] at hv
            cases ts with
            | nil =>
                have hg0 : D.gates u0 = .sum [] := by simp only [D, u0, hlt0, ↓reduceDIte, hu]; rfl
                have hg1 : D.gates u1 = .sum [] := by simp only [D, u1, hge1, hlt1, ↓reduceDIte, hsub, hu]; rfl
                rw [C.evalGate_sum hu, D.evalGate_sum hg0, D.evalGate_sum hg1]; simp
            | cons p _ => have := (hv p List.mem_cons_self).1; omega
        | prod c fs =>
            rw [hu] at hv
            cases fs with
            | nil =>
                have hg0 : D.gates u0 = .prod c [] := by simp only [D, u0, hlt0, ↓reduceDIte, hu]; rfl
                have hg1 : D.gates u1 = .prod c [] := by simp only [D, u1, hge1, hlt1, ↓reduceDIte, hsub, hu]; rfl
                rw [C.evalGate_prod hu, D.evalGate_prod hg0, D.evalGate_prod hg1]; simp
            | cons w _ => have := (hv.2.2 w List.mem_cons_self).1; omega
    | succ k ih =>
        intro u hdu
        have hv := C.valid u
        have hlt0 : u.val < C.numGates := u.isLt
        have hge1 : ¬ C.numGates + u.val < C.numGates := by omega
        have hlt1 : C.numGates + u.val < 2 * C.numGates := by omega
        have hsub : (⟨C.numGates + u.val - C.numGates, by omega⟩ : Fin C.numGates) = u :=
          Fin.ext (by change C.numGates + u.val - C.numGates = u.val; omega)
        let u0 : Fin D.numGates := ⟨u.val, by change u.val < 2 * C.numGates + 1; omega⟩
        let u1 : Fin D.numGates := ⟨C.numGates + u.val, by change C.numGates + u.val < 2 * C.numGates + 1; omega⟩
        cases hu : C.gates u with
        | const c =>
            have hg0 : D.gates u0 = .const c := by simp only [D, u0, hlt0, ↓reduceDIte, hu]
            have hg1 : D.gates u1 = .const c := by simp only [D, u1, hge1, hlt1, ↓reduceDIte, hsub, hu]
            rw [C.evalGate_const hu, D.evalGate_const hg0, D.evalGate_const hg1,
              MvPolynomial.rename_C, MvPolynomial.rename_C]
            exact ⟨rfl, rfl⟩
        | var x =>
            have hg0 : D.gates u0 = .var (segHalfEmb m Δ' 0 x) := by simp only [D, u0, hlt0, ↓reduceDIte, hu]
            have hg1 : D.gates u1 = .var (segHalfEmb m Δ' 1 x) := by
              simp only [D, u1, hge1, hlt1, ↓reduceDIte, hsub, hu]
            rw [C.evalGate_var hu, D.evalGate_var hg0, D.evalGate_var hg1,
              MvPolynomial.rename_X, MvPolynomial.rename_X]
            exact ⟨rfl, rfl⟩
        | sum ts =>
            rw [hu] at hv
            have hg0 : D.gates u0 =
                .sum (ts.map fun p =>
                  (p.1, ⟨p.2.val, by change p.2.val < 2 * C.numGates + 1; have := p.2.isLt; omega⟩)) := by
              simp only [D, u0, hlt0, ↓reduceDIte, hu]
            have hg1 : D.gates u1 =
                .sum (ts.map fun p => (p.1, ⟨C.numGates + p.2.val, by
                  change C.numGates + p.2.val < 2 * C.numGates + 1; have := p.2.isLt; omega⟩)) := by
              simp only [D, u1, hge1, hlt1, ↓reduceDIte, hsub, hu]
            rw [C.evalGate_sum hu, D.evalGate_sum hg0, D.evalGate_sum hg1, map_list_sum, map_list_sum,
              List.map_map, List.map_map, List.map_map, List.map_map]
            constructor
            · refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
              simp only [Function.comp_apply, map_mul, MvPolynomial.rename_C]
              rw [(ih p.2 (by have := (hv p hp).1; omega)).1]
            · refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
              simp only [Function.comp_apply, map_mul, MvPolynomial.rename_C]
              rw [(ih p.2 (by have := (hv p hp).1; omega)).2]
        | prod c fs =>
            rw [hu] at hv
            have hg0 : D.gates u0 =
                .prod c (fs.map fun w => ⟨w.val, by change w.val < 2 * C.numGates + 1; have := w.isLt; omega⟩) := by
              simp only [D, u0, hlt0, ↓reduceDIte, hu]
            have hg1 : D.gates u1 =
                .prod c (fs.map fun w => ⟨C.numGates + w.val, by
                  change C.numGates + w.val < 2 * C.numGates + 1; have := w.isLt; omega⟩) := by
              simp only [D, u1, hge1, hlt1, ↓reduceDIte, hsub, hu]
            rw [C.evalGate_prod hu, D.evalGate_prod hg0, D.evalGate_prod hg1, map_mul, map_mul,
              MvPolynomial.rename_C, MvPolynomial.rename_C, map_list_prod, map_list_prod,
              List.map_map, List.map_map, List.map_map, List.map_map]
            constructor
            · congr 1; refine congrArg List.prod (List.map_congr_left fun w hw => ?_)
              exact (ih w (by have := (hv.2.2 w hw).1; omega)).1
            · congr 1; refine congrArg List.prod (List.map_congr_left fun w hw => ?_)
              exact (ih w (by have := (hv.2.2 w hw).1; omega)).2
  refine ⟨D, ?_, ?_, ?_⟩
  · unfold MultilinAC0Circuit.eval
    have hne0 : ¬ 2 * C.numGates < C.numGates := by omega
    have hne1 : ¬ 2 * C.numGates < 2 * C.numGates := by omega
    have hg_out : D.gates D.output = .sum [(1, out0), (1, out1)] := by
      simp only [D, hne0, hne1, ↓reduceDIte]
    rw [D.evalGate_sum hg_out]
    have hcp := heval_copies (C.depth C.output) C.output (le_refl _)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, map_one, one_mul, out0, out1]
    rw [hcp.1, hcp.2]
    change MvPolynomial.rename (segHalfEmb m Δ' 0) C.eval + MvPolynomial.rename (segHalfEmb m Δ' 1) C.eval = _
    rw [he]; rfl
  · simp [D, hd]; omega
  · have hsz_D : D.size = 2 * C.size + 3 := by
      change (∑ g : Fin (2 * C.numGates + 1), (1 + (D.gates g).fanIn)) = 2 * C.size + 3
      rw [Fin.sum_univ_castSucc]
      have hne0 : ¬ 2 * C.numGates < C.numGates := by omega
      have hne1 : ¬ 2 * C.numGates < 2 * C.numGates := by omega
      have hlast : 1 + (D.gates (Fin.last (2 * C.numGates))).fanIn = 3 := by
        simp only [D, Fin.val_last, hne0, hne1, ↓reduceDIte, AC0Gate.fanIn, List.length_cons, List.length_nil]
      rw [hlast]
      let e : Fin C.numGates ⊕ Fin C.numGates ≃ Fin (2 * C.numGates) :=
        { toFun := fun s => match s with
            | .inl u => ⟨u.val, by have := u.isLt; omega⟩
            | .inr u => ⟨C.numGates + u.val, by have := u.isLt; omega⟩
          invFun := fun g => if h : g.val < C.numGates then .inl ⟨g.val, h⟩ else .inr ⟨g.val - C.numGates, by omega⟩
          left_inv := fun s => by
            cases s with
            | inl u => simp [u.isLt]
            | inr u => simp [show ¬ C.numGates + u.val < C.numGates by omega]
          right_inv := fun g => by
            by_cases h : g.val < C.numGates
            · simp [h]
            · apply Fin.ext; simp [h]; omega }
      rw [← e.sum_comp, Fintype.sum_sum_type]
      have hs0 : ∑ u : Fin C.numGates, (1 + (D.gates (e (.inl u)).castSucc).fanIn) = C.size := by
        unfold MultilinAC0Circuit.size; refine Finset.sum_congr rfl fun u _ => ?_
        simp only [e, Equiv.coe_fn_mk, Fin.castSucc_mk, D, u.isLt, ↓reduceDIte]
        cases C.gates u <;> simp [AC0Gate.fanIn]
      have hs1 : ∑ u : Fin C.numGates, (1 + (D.gates (e (.inr u)).castSucc).fanIn) = C.size := by
        unfold MultilinAC0Circuit.size; refine Finset.sum_congr rfl fun u _ => ?_
        have hge : ¬ C.numGates + u.val < C.numGates := by omega
        have hlt2 : C.numGates + u.val < 2 * C.numGates := by have := u.isLt; omega
        have hsub : (⟨C.numGates + u.val - C.numGates, by have := u.isLt; omega⟩ : Fin C.numGates) = u :=
          Fin.ext (by change C.numGates + u.val - C.numGates = u.val; omega)
        simp only [e, Equiv.coe_fn_mk, Fin.castSucc_mk, D, hge, hlt2, ↓reduceDIte, hsub]
        cases C.gates u <;> simp [AC0Gate.fanIn]
      rw [hs0, hs1]; ring
    omega

/-- Map coefficients of a `RawProdML R n d` tree along a ring homomorphism `ψ : R →+* S`. -/
private def mapCoeffProd {R S : Type} [CommSemiring R] [CommSemiring S] {n : Nat} (ψ : R →+* S) :
    ∀ {d : Nat}, RawProdML R n d → RawProdML S n d
  | 0, (c, fs) => (ψ c, fs.map (RawLinForm.mapCoeff ψ))
  | _ + 1, (c, fs) => (ψ c, fs.map fun p => (p.1.map (mapCoeffProd ψ), p.2))

private theorem mapCoeffProd_vars {R S : Type} [CommSemiring R] [CommSemiring S] {n : Nat}
    (ψ : R →+* S) : ∀ {d : Nat} (t : RawProdML R n d), RawProdML.vars (mapCoeffProd ψ t) = RawProdML.vars t
  | 0, (_, fs) => by simp [mapCoeffProd, RawProdML.vars, List.foldr_map, RawLinForm.mapCoeff, RawLinForm.vars]
  | _ + 1, (_, fs) => by simp [mapCoeffProd, RawProdML.vars, List.foldr_map]

private theorem mapCoeffProd_isValid {R S : Type} [CommSemiring R] [CommSemiring S] {n : Nat}
    (ψ : R →+* S) : ∀ {d : Nat} {t : RawProdML R n d}, RawProdML.IsValid t →
      RawProdML.IsValid (mapCoeffProd ψ t)
  | 0, (_, fs), ht => by
      refine ⟨?_, fun L hL => ?_⟩
      · have : (fs.map (RawLinForm.mapCoeff ψ)).map RawLinForm.vars = fs.map RawLinForm.vars := by
          rw [List.map_map]; rfl
        rw [this]; exact ht.1
      · obtain ⟨L₀, hL₀, rfl⟩ := List.mem_map.mp hL
        refine ⟨fun p hp => ?_, (ht.2 L₀ hL₀).2⟩
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        exact (ht.2 L₀ hL₀).1 q hq
  | _ + 1, (_, fs), ht => by
      refine ⟨?_, fun p hp => ?_⟩
      · have : (fs.map fun p => (p.1.map (mapCoeffProd ψ), p.2)).map Prod.snd = fs.map Prod.snd := by
          rw [List.map_map]; rfl
        rw [this]; exact ht.1
      · obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
        refine ⟨(ht.2 p₀ hp₀).1, fun t' ht' => ?_⟩
        obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht'
        exact ⟨mapCoeffProd_isValid ψ ((ht.2 p₀ hp₀).2 t₀ ht₀).1,
          by rw [mapCoeffProd_vars]; exact ((ht.2 p₀ hp₀).2 t₀ ht₀).2⟩

private theorem mapCoeffProd_internalSumFanInLe {R S : Type} [CommSemiring R] [CommSemiring S]
    {n B : Nat} (ψ : R →+* S) :
    ∀ {d : Nat} {t : RawProdML R n d}, RawProdML.InternalSumFanInLe B t →
      RawProdML.InternalSumFanInLe B (mapCoeffProd ψ t)
  | 0, (_, _), _ => trivial
  | _ + 1, (_, fs), ht => by
      intro p hp
      obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
      refine ⟨by simpa using (ht p₀ hp₀).1, fun t' ht' => ?_⟩
      obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht'
      exact mapCoeffProd_internalSumFanInLe ψ ((ht p₀ hp₀).2 t₀ ht₀)

private theorem mapCoeffProd_eval {R S : Type} [CommSemiring R] [CommSemiring S] {n : Nat}
    (ψ : R →+* S) : ∀ {d : Nat} (t : RawProdML R n d),
      RawProdML.eval (mapCoeffProd ψ t) = MvPolynomial.map ψ (RawProdML.eval t)
  | 0, (c, fs) => by
      simp only [mapCoeffProd, RawProdML.eval, map_mul, MvPolynomial.map_C, map_list_prod, List.map_map]
      congr 1; exact congrArg List.prod (List.map_congr_left fun L _ => RawLinForm.eval_mapCoeff ψ L)
  | _ + 1, (c, fs) => by
      simp only [mapCoeffProd, RawProdML.eval, map_mul, MvPolynomial.map_C, map_list_prod, List.map_map]
      congr 1; refine congrArg List.prod (List.map_congr_left fun p _ => ?_)
      simp only [Function.comp_apply, map_list_sum, List.map_map]
      exact congrArg List.sum (List.map_congr_left fun t _ => mapCoeffProd_eval ψ t)

/-- Tree-level form of `cels_thm13`: any `SumMLTree F (celsNumVars P.m (d + 1)) d` computing
`celsPoly F P.m (d + 1)` with fan-in bound `S` satisfies `exp(P.q / (2 * (d + 1))) / 3 < S`. -/
private theorem cels_thm13_tree {F : Type} [Field F] (P : CELSParams) (d S : Nat)
    (Φ : SumMLTree F (celsNumVars P.m (d + 1)) d)
    (hlen : Φ.terms.length ≤ S) (hfan : Φ.InternalSumFanInLe S)
    (hΦeval : Φ.eval = celsPoly F P.m (d + 1)) :
    Real.exp (P.q / (2 * ((d + 1 : Nat) : ℝ))) / 3 < (S : ℝ) := by
  by_contra hle; push Not at hle
  have hS : 3 * (S : ℝ) ≤ Real.exp (P.q / (2 * ((d + 1 : Nat) : ℝ))) := by linarith
  let Gtop : SegFamily P.m d P.m (celsNumVars P.m (d + 1)) :=
    { emb := celsTopSegEmb P.m d
      disjoint_segs := fun hne => celsTopSegEmb_disjoint hne
      activeLocal := fun _ => Finset.univ
      yExt := ∅, zExt := ∅
      disjoint_yzExt := Finset.disjoint_empty_left _
      disjoint_yExt_segs := fun _ => Finset.disjoint_empty_left _
      disjoint_zExt_segs := fun _ => Finset.disjoint_empty_left _ }
  have hdens : ∀ j : Fin P.m,
      (1 : ℝ) * ((2 * celsNumVars P.m d : Nat) : ℝ) ≤ ((Gtop.activeLocal j).card : ℝ) := by
    intro j; simp [Gtop, Finset.card_univ, Fintype.card_fin]
  have h1m : 1 ≤ (1 : ℝ) ^ 4 * (P.m : ℝ) := by
    have : (1 : ℝ) ≤ (P.m : ℝ) := by exact_mod_cast P.hm_pos
    linarith
  have hprob := cels_thm16 P (d + 1) (by omega) hS d (by omega) P.m 1 (by omega)
    zero_lt_one (le_refl 1) h1m Gtop hdens Φ hlen hfan
  have hall_one : ∀ ω : Fin P.m → SegSample P.m d,
      relrk (Gtop.liveY P.hm_pos ω) (Gtop.liveZ P.hm_pos ω)
        ((Gtop.toVarRestr P.hm_pos ω).apply Φ.eval) = 1 := by
    intro ω
    have htv : Gtop.totalVars = Finset.univ := by
      ext v
      simp only [SegFamily.totalVars, SegFamily.allActive, SegFamily.activeSet, Gtop,
        Finset.union_empty, Finset.mem_univ, iff_true, Finset.mem_biUnion, Finset.mem_image]
      have hnd : 0 < 2 * celsNumVars P.m d := by have := celsNumVars_pos P.hm_pos d; omega
      have hvlt : v.val < P.m * (2 * celsNumVars P.m d) := by
        have h1 : v.val < 2 * P.m * celsNumVars P.m d := (celsNumVars_succ P.m d) ▸ v.isLt
        linarith
      let ℓ : Fin P.m := ⟨v.val / (2 * celsNumVars P.m d), Nat.div_lt_of_lt_mul (by linarith)⟩
      let u : Fin (2 * celsNumVars P.m d) := ⟨v.val % (2 * celsNumVars P.m d), Nat.mod_lt _ hnd⟩
      refine ⟨ℓ, trivial, u, trivial, Fin.ext ?_⟩
      change (v.val / (2 * celsNumVars P.m d)) * (2 * celsNumVars P.m d) +
        v.val % (2 * celsNumVars P.m d) = v.val
      have := Nat.div_add_mod v.val (2 * celsNumVars P.m d); linarith
    have hrestr : Gtop.toVarRestr P.hm_pos ω = celsSampleToRestr P.m P.hm_pos (d + 1) ω := by
      funext v
      have hnd : 0 < 2 * celsNumVars P.m d := by have := celsNumVars_pos P.hm_pos d; omega
      have hvlt : v.val < P.m * (2 * celsNumVars P.m d) := by
        have h1 : v.val < 2 * P.m * celsNumVars P.m d := (celsNumVars_succ P.m d) ▸ v.isLt
        linarith
      let ℓ : Fin P.m := ⟨v.val / (2 * celsNumVars P.m d), Nat.div_lt_of_lt_mul (by linarith)⟩
      let u : Fin (2 * celsNumVars P.m d) := ⟨v.val % (2 * celsNumVars P.m d), Nat.mod_lt _ hnd⟩
      have hv_eq : celsTopSegEmb P.m d ℓ u = v := Fin.ext (by
        change (v.val / (2 * celsNumVars P.m d)) * (2 * celsNumVars P.m d) +
          v.val % (2 * celsNumVars P.m d) = v.val
        have := Nat.div_add_mod v.val (2 * celsNumVars P.m d); linarith)
      rw [← hv_eq]
      exact (Gtop.toVarRestr_emb P.hm_pos ω ℓ u).trans (celsSampleToRestr_succ_topSeg P.hm_pos d ω ℓ u).symm
    have hly : Gtop.liveY P.hm_pos ω = (celsSampleToRestr P.m P.hm_pos (d + 1) ω).ySet := by
      simp [SegFamily.liveY, htv, hrestr]
    have hlz : Gtop.liveZ P.hm_pos ω = (celsSampleToRestr P.m P.hm_pos (d + 1) ω).zSet := by
      simp [SegFamily.liveZ, htv, hrestr]
    rw [hly, hlz, hrestr, hΦeval]
    exact (celsPoly_restr_full_rank F P.hm_pos (d + 1) ω).2.2
  have hlt1 := celsThresh_lt_one P (by omega : 1 ≤ d + 1) (by omega : d < d + 1)
  have hp1 : (multiSegProbSpace P.hm_pos d P.m).probOfEvent
      (fun ω => celsThresh P (d + 1) d ≤
        relrk (Gtop.liveY P.hm_pos ω) (Gtop.liveZ P.hm_pos ω)
          ((Gtop.toVarRestr P.hm_pos ω).apply Φ.eval)) = 1 := by
    unfold FinProbSpace.probOfEvent
    have hfilt : (Finset.univ.filter fun ω : Fin P.m → SegSample P.m d =>
        celsThresh P (d + 1) d ≤ relrk (Gtop.liveY P.hm_pos ω) (Gtop.liveZ P.hm_pos ω)
          ((Gtop.toVarRestr P.hm_pos ω).apply Φ.eval)) = Finset.univ := by
      ext ω; simp [hall_one ω, le_of_lt hlt1]
    rw [hfilt]; exact (multiSegProbSpace P.hm_pos d P.m).sum_one
  linarith

private theorem cels_cor15_from_gate {F : Type} [Field F] (P : CELSParams) {Δ' : Nat} (hΔ' : 1 ≤ Δ')
    (C' : MultilinAC0Circuit F (2 * celsNumVars P.m Δ')) (g : Fin C'.numGates) (c₀ : F)
    (hpdg : C'.prodDepth g ≤ Δ') (hcg : MvPolynomial.C c₀ * C'.evalGate g = celsOddPoly F P.m Δ') :
    Real.exp (P.q / (2 * (Δ' : ℝ))) / 3 < (C'.size : ℝ) := by
  classical
  let Cg : MultilinAC0Circuit F (2 * celsNumVars P.m Δ') :=
    { numGates := C'.numGates, gates := C'.gates, output := g,
      vars := C'.vars, depth := C'.depth, prodDepth := C'.prodDepth, valid := C'.valid }
  have hCg_evalGate : ∀ u : Fin C'.numGates, Cg.evalGate u = C'.evalGate u := by
    intro u
    induction h : C'.depth u using Nat.strong_induction_on generalizing u with
    | h k ih =>
        cases hgu : C'.gates u with
        | const a =>
            rw [Cg.evalGate_const (show Cg.gates u = _ from hgu), C'.evalGate_const hgu]
        | var x =>
            rw [Cg.evalGate_var (show Cg.gates u = _ from hgu), C'.evalGate_var hgu]
        | sum cs =>
            rw [Cg.evalGate_sum (show Cg.gates u = _ from hgu), C'.evalGate_sum hgu]
            have hval := C'.valid u; rw [hgu] at hval
            exact congrArg List.sum (List.map_congr_left fun p hp => by
              have hlt := (hval p hp).1
              rw [ih (C'.depth p.2) (h ▸ hlt) p.2 rfl])
        | prod a fs =>
            rw [Cg.evalGate_prod (show Cg.gates u = _ from hgu), C'.evalGate_prod hgu]
            have hval := C'.valid u; rw [hgu] at hval
            congr 1; exact congrArg List.prod (List.map_congr_left fun v hv => by
              have hlt := (hval.2.2 v hv).1
              exact ih (C'.depth v) (h ▸ hlt) v rfl)
  have hCg_eval : Cg.eval = C'.evalGate g := hCg_evalGate g
  let n₀ := celsNumVars P.m Δ'
  let emb0 : Fin n₀ → Fin (2 * n₀) := segHalfEmb P.m Δ' 0
  let inv0 : Fin (2 * n₀) → Option (Fin n₀) := fun v =>
    if h : v.val < n₀ then some ⟨v.val, h⟩ else none
  have hleft : ∀ x : Fin n₀, inv0 (emb0 x) = some x := fun x => by
    have hlt : (emb0 x).val < n₀ := by
      change 0 * n₀ + x.val < n₀; simp [x.isLt]
    simp only [inv0, hlt, ↓reduceDIte, Option.some.injEq]
    exact Fin.ext (by change 0 * n₀ + x.val = x.val; omega)
  have hright : ∀ v x, inv0 v = some x → emb0 x = v := fun v x h => by
    dsimp only [inv0] at h
    by_cases hlt : v.val < n₀
    · simp only [hlt, ↓reduceDIte, Option.some.injEq] at h
      subst h; apply Fin.ext; simp [emb0, segHalfEmb]
    · simp only [hlt, ↓reduceDIte] at h; cases h
  let Cproj := Cg.project emb0 inv0 hleft hright
  obtain ⟨d, hd_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Δ' ≠ 0)
  have hpd_proj : Cproj.prodDepth Cproj.output ≤ d + 1 := by
    change C'.prodDepth g ≤ d.succ
    rw [← hd_eq]; exact hpdg
  obtain ⟨Φp, hlenp, hfanp, hevalp⟩ := Cproj.exists_sumMLTree hpd_proj
  let ev0 : MvPolynomial (Fin (2 * n₀)) F →+* F := MvPolynomial.eval (fun _ => (0 : F))
  let Φfin : SumMLTree F n₀ d :=
    { terms := Φp.terms.map fun t => RawProdML.scale c₀ (mapCoeffProd ev0 t)
      valid := fun t ht => by
        obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
        exact RawProdML.isValid_scale c₀ (mapCoeffProd_isValid ev0 (Φp.valid t₀ ht₀)) }
  have hproj_sz : Cproj.size = C'.size := Cg.project_size emb0 inv0 hleft hright
  have hfin_len : Φfin.terms.length ≤ C'.size := by simpa [Φfin, hproj_sz] using hlenp
  have hfin_fan : Φfin.InternalSumFanInLe C'.size := by
    intro t ht; obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
    exact RawProdML.internalSumFanInLe_scale c₀ (mapCoeffProd_internalSumFanInLe ev0 (hproj_sz ▸ hfanp t₀ ht₀))
  have hfin_eval : Φfin.eval = celsPoly F P.m Δ' := by
    have hsum_scale : Φfin.eval = MvPolynomial.C c₀ * MvPolynomial.map ev0 Φp.eval := by
      unfold SumMLTree.eval; dsimp only [Φfin]
      rw [map_list_sum, List.map_map, List.map_map]
      have haux : ∀ ls : List (RawProdML (MvPolynomial (Fin (2 * n₀)) F) n₀ d),
          (ls.map fun t => RawProdML.eval (RawProdML.scale c₀ (mapCoeffProd ev0 t))).sum =
            MvPolynomial.C c₀ * (ls.map fun t => MvPolynomial.map ev0 (RawProdML.eval t)).sum := by
        intro ls; induction ls with
        | nil => simp
        | cons a tl ih =>
            rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
              RawProdML.eval_scale, mapCoeffProd_eval, ih, mul_add]
      simpa only [Function.comp_def] using haux Φp.terms
    rw [hsum_scale, hevalp, Cg.map_eval_project emb0 inv0 hleft hright (fun _ => (0 : F)), hCg_eval]
    let subF : Fin (2 * n₀) → MvPolynomial (Fin n₀) F :=
      fun v => match inv0 v with | some j => MvPolynomial.X j | none => MvPolynomial.C 0
    change MvPolynomial.C c₀ * MvPolynomial.eval₂ MvPolynomial.C subF (C'.evalGate g) = celsPoly F P.m Δ'
    rw [← MvPolynomial.eval₂_C (MvPolynomial.C : F →+* MvPolynomial (Fin n₀) F) subF c₀,
      ← MvPolynomial.eval₂_mul, hcg]
    unfold celsOddPoly
    rw [MvPolynomial.eval₂_add, MvPolynomial.eval₂_rename, MvPolynomial.eval₂_rename]
    have h0 : MvPolynomial.eval₂ MvPolynomial.C (subF ∘ segHalfEmb P.m Δ' 0)
        (celsPoly F P.m Δ') = celsPoly F P.m Δ' := by
      have hf : (subF ∘ segHalfEmb P.m Δ' 0) = MvPolynomial.X := by
        funext x; simp only [Function.comp_apply, subF, show segHalfEmb P.m Δ' 0 x = emb0 x from rfl, hleft]
      rw [hf]
      exact MvPolynomial.eval₂_eta (celsPoly F P.m Δ')
    have h1 : MvPolynomial.eval₂ MvPolynomial.C (subF ∘ segHalfEmb P.m Δ' 1)
        (celsPoly F P.m Δ') = 0 := by
      have hf : (subF ∘ segHalfEmb P.m Δ' 1) = fun _ => (0 : MvPolynomial (Fin n₀) F) := by
        funext x
        have hge : ¬ (segHalfEmb P.m Δ' 1 x).val < n₀ := by
          simp only [segHalfEmb, Function.Embedding.coeFn_mk, Fin.val_one, one_mul, n₀]; omega
        simp only [Function.comp_apply, subF, inv0, hge, ↓reduceDIte, map_zero]
      rw [hf]
      exact celsPoly_aeval_zero F P.hm_pos Δ'
    rw [h0, h1, add_zero]
  subst hd_eq
  exact cels_thm13_tree P d C'.size Φfin hfin_len hfin_fan hfin_eval

/-- **Consecutive Alternating-Depth Hierarchy (`CELS '18` Corollary 15):**
over every field `F` and every `P : CELSParams`, consecutive alternating depths `Δ + 1` and `Δ`
are exponentially separated for BOTH parities of `Δ`:
1. **Even `Δ = 2 * Δ'` (`Δ' ≥ 1`):** `celsPoly F P.m Δ'` has a depth-`(2Δ' + 1)` circuit of size
   `≤ 6 * celsNumVars P.m Δ'`, whereas every strictly alternating circuit of depth `≤ 2Δ'` computing
   it has size `> exp(P.q / (2 * Δ')) / 3`;
2. **Odd `Δ = 2 * Δ' + 1` (`Δ' ≥ 1`):** `celsOddPoly F P.m Δ'` has a depth-`(2Δ' + 2)` circuit of
   size `≤ 6 * (2 * celsNumVars P.m Δ')`, whereas every strictly alternating circuit of depth
   `≤ 2Δ' + 1` computing it has size `> exp(P.q / (2 * Δ')) / 3`. -/
theorem cels_cor15 {F : Type} [Field F] (P : CELSParams) {Δ' : Nat} (hΔ' : 1 ≤ Δ') :
    -- (1) Even `Δ = 2 * Δ'`
    ((∃ C_ub : MultilinAC0Circuit F (celsNumVars P.m Δ'),
        C_ub.eval = celsPoly F P.m Δ' ∧ C_ub.depth C_ub.output = 2 * Δ' + 1 ∧
        C_ub.size ≤ 6 * celsNumVars P.m Δ') ∧
      (∀ C_lb : MultilinAC0Circuit F (celsNumVars P.m Δ'),
        ac0IsStrictlyAlternating C_lb → C_lb.depth C_lb.output ≤ 2 * Δ' →
        C_lb.eval = celsPoly F P.m Δ' →
        Real.exp (P.q / (2 * (Δ' : ℝ))) / 3 < (C_lb.size : ℝ))) ∧
    -- (2) Odd `Δ = 2 * Δ' + 1`
    ((∃ C_ub : MultilinAC0Circuit F (2 * celsNumVars P.m Δ'),
        C_ub.eval = celsOddPoly F P.m Δ' ∧ C_ub.depth C_ub.output = 2 * Δ' + 2 ∧
        C_ub.size ≤ 6 * (2 * celsNumVars P.m Δ')) ∧
      (∀ C_lb : MultilinAC0Circuit F (2 * celsNumVars P.m Δ'),
        ac0IsStrictlyAlternating C_lb → C_lb.depth C_lb.output ≤ 2 * Δ' + 1 →
        C_lb.eval = celsOddPoly F P.m Δ' →
        Real.exp (P.q / (2 * (Δ' : ℝ))) / 3 < (C_lb.size : ℝ))) := by
  refine ⟨⟨?_, ?_⟩, ⟨celsOddPoly_linear_size_circuit F P.hm_pos hΔ', ?_⟩⟩
  · obtain ⟨C_ub, he, _, _, hd, hsz⟩ := celsPoly_linear_size_circuit F P.hm_pos Δ' hΔ'
    exact ⟨C_ub, he, hd, by omega⟩
  · intro C_lb halt hdep heval
    let C' := ac0WithOptProdDepth C_lb halt
    have hpd : C'.prodDepth C'.output ≤ Δ' := by
      dsimp only [C', ac0WithOptProdDepth]
      cases hgo : C_lb.gates C_lb.output with
      | const _ => dsimp only; omega
      | var _ => dsimp only; omega
      | sum _ => dsimp only; omega
      | prod _ fs => cases fs <;> (dsimp only; omega)
    have hC'_ev : C'.eval = celsPoly F P.m Δ' := by
      change (ac0WithOptProdDepth C_lb halt).evalGate C_lb.output = celsPoly F P.m Δ'
      rw [ac0WithOptProdDepth_evalGate C_lb halt]; exact heval
    have hlb := cels_thm13 P hΔ' C' hpd hC'_ev
    rwa [ac0WithOptProdDepth_size C_lb halt] at hlb
  · intro C_lb halt hdep heval
    classical
    let C' := ac0WithOptProdDepth C_lb halt
    have hC'_eval : C'.eval = celsOddPoly F P.m Δ' := by
      change (ac0WithOptProdDepth C_lb halt).evalGate C_lb.output = celsOddPoly F P.m Δ'
      rw [ac0WithOptProdDepth_evalGate C_lb halt]; exact heval
    have hC'_sz : C'.size = C_lb.size := ac0WithOptProdDepth_size C_lb halt
    have hfrom_gate : ∀ (g : Fin C'.numGates) (c₀ : F),
        C'.prodDepth g ≤ Δ' → MvPolynomial.C c₀ * C'.evalGate g = celsOddPoly F P.m Δ' →
        Real.exp (P.q / (2 * (Δ' : ℝ))) / 3 < (C_lb.size : ℝ) := fun g c₀ hpdg hcg => by
      have := cels_cor15_from_gate P hΔ' C' g c₀ hpdg hcg
      rwa [hC'_sz] at this
    -- Branch on `C'.gates C'.output`:
    cases hg : C'.gates C'.output with
    | const _ | var _ | sum _ =>
        have hpd_out : C'.prodDepth C'.output ≤ Δ' := by
          dsimp only [C', ac0WithOptProdDepth] at hg ⊢
          cases hgo : C_lb.gates C_lb.output with
          | const _ => dsimp only; omega
          | var _ => dsimp only; omega
          | sum _ => dsimp only; omega
          | prod _ fs =>
              cases fs with
              | nil => dsimp only; omega
              | cons _ _ => rw [hgo] at hg; cases hg
        exact hfrom_gate C'.output 1 hpd_out (by rw [map_one, one_mul]; exact hC'_eval)
    | prod c fs =>
        have hval_out := C'.valid C'.output
        rw [hg] at hval_out
        have hC'_prod : MvPolynomial.C c * (fs.map C'.evalGate).prod = celsOddPoly F P.m Δ' := by
          rw [← C'.evalGate_prod hg]; exact hC'_eval
        have haux : ∀ (ls : List (Fin C'.numGates)) (c₁ : F),
            (ls.map C'.vars).Pairwise Disjoint →
            MvPolynomial.C c₁ * (ls.map C'.evalGate).prod = celsOddPoly F P.m Δ' →
            ∃ u₀ ∈ ls, ∃ c₀ : F, MvPolynomial.C c₀ * C'.evalGate u₀ = celsOddPoly F P.m Δ' := by
          intro ls; induction ls with
          | nil =>
              intro c₁ _ hconst
              exfalso
              simp only [List.map_nil, List.prod_nil, mul_one] at hconst
              let evHalf : MvPolynomial (Fin (2 * celsNumVars P.m Δ')) F →ₐ[F]
                  MvPolynomial (Fin (celsNumVars P.m Δ')) F :=
                MvPolynomial.aeval fun v =>
                  if h : v.val < celsNumVars P.m Δ' then MvPolynomial.X ⟨v.val, h⟩ else 0
              have hleft_ev : evHalf (MvPolynomial.C c₁) = MvPolynomial.C c₁ := by simp [evHalf]
              have hright_ev : evHalf (celsOddPoly F P.m Δ') = celsPoly F P.m Δ' := by
                unfold celsOddPoly; rw [map_add]
                have h0 : evHalf (MvPolynomial.rename (segHalfEmb P.m Δ' 0) (celsPoly F P.m Δ')) =
                    celsPoly F P.m Δ' := by
                  rw [MvPolynomial.aeval_rename]
                  have hf : ((fun v : Fin (2 * celsNumVars P.m Δ') =>
                      if h : v.val < celsNumVars P.m Δ' then MvPolynomial.X ⟨v.val, h⟩ else (0 : MvPolynomial _ F)) ∘
                      segHalfEmb P.m Δ' 0) = MvPolynomial.X := by
                    funext x
                    have hlt : (segHalfEmb P.m Δ' 0 x).val < celsNumVars P.m Δ' := by
                      change 0 * celsNumVars P.m Δ' + x.val < celsNumVars P.m Δ'; simp [x.isLt]
                    simp only [Function.comp_apply, hlt, ↓reduceDIte]
                    congr 1; exact Fin.ext (by change 0 * celsNumVars P.m Δ' + x.val = x.val; omega)
                  rw [hf, MvPolynomial.aeval_X_left]; rfl
                have h1 : evHalf (MvPolynomial.rename (segHalfEmb P.m Δ' 1) (celsPoly F P.m Δ')) = 0 := by
                  rw [MvPolynomial.aeval_rename]
                  have hf : ((fun v : Fin (2 * celsNumVars P.m Δ') =>
                      if h : v.val < celsNumVars P.m Δ' then
                        MvPolynomial.X (⟨v.val, h⟩ : Fin (celsNumVars P.m Δ'))
                      else (0 : MvPolynomial (Fin (celsNumVars P.m Δ')) F)) ∘
                      segHalfEmb P.m Δ' 1) = fun _ => (0 : MvPolynomial (Fin (celsNumVars P.m Δ')) F) := by
                    funext x
                    have hge : ¬ (segHalfEmb P.m Δ' 1 x).val < celsNumVars P.m Δ' := by
                      simp only [segHalfEmb, Function.Embedding.coeFn_mk, Fin.val_one, one_mul]; omega
                    simp [hge]
                  rw [hf]; exact celsPoly_aeval_zero F P.hm_pos Δ'
                rw [h0, h1, add_zero]
              have hcpoly : MvPolynomial.C c₁ = celsPoly F P.m Δ' := by
                rw [← hleft_ev, hconst, hright_ev]
              have hc1_0 : MvPolynomial.C c₁ = (0 : MvPolynomial (Fin (celsNumVars P.m Δ')) F) := by
                have h0 := celsPoly_aeval_zero F P.hm_pos Δ'
                rw [← hcpoly, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq] at h0
                exact h0
              rw [hc1_0] at hcpoly
              have hex_ω : ∃ ω₀ : CELSRestrSample P.m Δ', True := by
                cases Δ' with
                | zero => exact ⟨(), trivial⟩
                | succ d =>
                    let s0 : SegSample P.m d :=
                      Sum.inr (Sum.inr (⟨0, celsNumVars_pos P.hm_pos d⟩, ⟨0, celsNumVars_pos P.hm_pos d⟩))
                    exact ⟨fun _ => s0, trivial⟩
              obtain ⟨ω₀, _⟩ := hex_ω
              have hf := (celsPoly_restr_full_rank F P.hm_pos Δ' ω₀).2.2
              rw [← hcpoly, map_zero] at hf; unfold relrk at hf
              have hm0 : partMatrix (celsSampleToRestr P.m P.hm_pos Δ' ω₀).ySet
                  (celsSampleToRestr P.m P.hm_pos Δ' ω₀).zSet
                  (0 : MvPolynomial (Fin (celsNumVars P.m Δ')) F) = 0 := by ext r col; simp [partMatrix]
              rw [hm0] at hf; simp at hf
          | cons u tl ih =>
              intro c₁ hpw heq_ls
              obtain ⟨hu_disj, htl_pw⟩ := List.pairwise_cons.mp hpw
              let Vtl := (tl.map C'.vars).foldr (· ∪ ·) ∅
              have hdisj_u : Disjoint (C'.vars u) Vtl := by
                rw [Finset.disjoint_left]; intro v hvu hvtl
                have hmem : ∀ ls : List (Fin C'.numGates),
                    v ∈ (ls.map C'.vars).foldr (· ∪ ·) ∅ → ∃ w ∈ ls, v ∈ C'.vars w := by
                  intro ls; induction ls with
                  | nil => simp
                  | cons a t iha =>
                      intro hv; simp only [List.map_cons, List.foldr_cons, Finset.mem_union] at hv
                      rcases hv with h | h
                      · exact ⟨a, List.mem_cons_self, h⟩
                      · obtain ⟨w, hw, hvw⟩ := iha h; exact ⟨w, List.mem_cons_of_mem a hw, hvw⟩
                obtain ⟨w, hw, hvw⟩ := hmem tl hvtl
                exact Finset.disjoint_left.mp (hu_disj (C'.vars w) (List.mem_map.mpr ⟨w, hw, rfl⟩)) hvu hvw
              have hdep_u : DependsOnlyOn (C'.evalGate u) (C'.vars u) := C'.evalGate_dependsOnlyOn u
              have hdep_tl : DependsOnlyOn (MvPolynomial.C c₁ * (tl.map C'.evalGate).prod) Vtl := by
                have hdep_ls : ∀ ls : List (Fin C'.numGates),
                    DependsOnlyOn (ls.map C'.evalGate).prod ((ls.map C'.vars).foldr (· ∪ ·) ∅) := by
                  intro ls; induction ls with
                  | nil => simpa using dependsOnlyOn_C (1 : F) (∅ : Finset (Fin (2 * celsNumVars P.m Δ')))
                  | cons a t iha =>
                      simp only [List.map_cons, List.prod_cons, List.foldr_cons]
                      exact dependsOnlyOn_mul (C'.evalGate_dependsOnlyOn a) iha
                simpa [Vtl, Finset.union_idempotent] using
                  dependsOnlyOn_mul (dependsOnlyOn_C c₁ Vtl) (hdep_ls tl)
              have hfac : C'.evalGate u * (MvPolynomial.C c₁ * (tl.map C'.evalGate).prod) = celsOddPoly F P.m Δ' := by
                simp only [List.map_cons, List.prod_cons] at heq_ls
                rw [← heq_ls]; ring
              rcases celsOddPoly_disjoint_irreducible P.hm_pos hdisj_u hdep_u hdep_tl hfac with hu_const | htl_const
              · have hu_eq : C'.evalGate u = MvPolynomial.C ((C'.evalGate u).coeff 0) := by
                  ext μ; by_cases hμ : μ = 0
                  · subst hμ; simp
                  · rw [MvPolynomial.coeff_C]; simp only [Ne.symm hμ, ↓reduceIte]
                    by_contra hne; exact hμ (hu_const μ (MvPolynomial.mem_support_iff.mpr hne))
                rw [hu_eq] at hfac
                have hfac' : MvPolynomial.C ((C'.evalGate u).coeff 0 * c₁) * (tl.map C'.evalGate).prod =
                    celsOddPoly F P.m Δ' := by
                  rw [map_mul, mul_assoc]; exact hfac
                obtain ⟨u₀, hu₀, c₀, hc₀⟩ := ih ((C'.evalGate u).coeff 0 * c₁) htl_pw hfac'
                exact ⟨u₀, List.mem_cons_of_mem u hu₀, c₀, hc₀⟩
              · let Q : MvPolynomial (Fin (2 * celsNumVars P.m Δ')) F :=
                  MvPolynomial.C c₁ * (tl.map C'.evalGate).prod
                have htl_eq : Q = MvPolynomial.C (Q.coeff 0) := by
                  ext μ; by_cases hμ : μ = 0
                  · subst hμ; simp
                  · rw [MvPolynomial.coeff_C]; simp only [Ne.symm hμ, ↓reduceIte]
                    by_contra hne; exact hμ (htl_const μ (MvPolynomial.mem_support_iff.mpr hne))
                have hfac' : MvPolynomial.C (Q.coeff 0) * C'.evalGate u = celsOddPoly F P.m Δ' :=
                  (congrArg (· * C'.evalGate u) htl_eq.symm).trans ((mul_comm Q _).trans hfac)
                exact ⟨u, List.mem_cons_self, Q.coeff 0, hfac'⟩
        obtain ⟨u₀, hu₀, c₀, hc₀⟩ := haux fs c hval_out.2.1 hC'_prod
        have hpd_u0 : C'.prodDepth u₀ ≤ Δ' := by
          have hdu := (hval_out.2.2 u₀ hu₀).1
          have hpu := (hval_out.2.2 u₀ hu₀).2.1
          have hpd_top : C'.prodDepth C'.output ≤ Δ' + 1 := by
            dsimp only [C', ac0WithOptProdDepth]
            cases hgo : C_lb.gates C_lb.output with
            | const _ => dsimp only; omega
            | var _ => dsimp only; omega
            | sum _ => dsimp only; omega
            | prod _ fs' => cases fs' <;> (dsimp only; omega)
          omega
        exact hfrom_gate u₀ c₀ hpd_u0 hc₀

end PNP.CELS18SuperconstantDepthHierarchy
