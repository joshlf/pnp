/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import PNP.Boppana97AC0AvgSensTheorem
import PNP.Rossman19CriticalityCore
import PNP.Rossman19SizeDNFSwitchingAndAvgSensCore
import PNP.Rossman19CriticalityDTSizeCore
import PNP.Rossman19CanonicalTreeUnpackCore

/-!
# Regular `AC⁰` Formula Criticality Theorem and Depth-`d` Switching Lemmas (Rossman 2019)

This module formalizes Sections 7–8 of Benjamin Rossman, *Criticality of Regular Formulas*,
34th Computational Complexity Conference (CCC 2019), LIPIcs Vol. 137, pp. 1:1–1:28
(`doi:10.4230/LIPIcs.CCC.2019.1`), together with the general `AC⁰` circuit criticality corollary
(Section 1.2) and the formal refutation of Section 9's omitted monotonicity claim.

## Main Results

1. **Serial and Single-Formula Depth-`d` Switching Lemmas (`Section 1`, Props. 25 & 27):**
   - `rossman19_prop27_serial_switching` (for arbitrary `OR`/`AND` polarities, using Lemma 9 at
     `ε = 1 / 2` and repaired Lemma 12 via causal selector strategy `exists_optimal_serial_strategy`)
     and `rossman19_prop25_depth_d_switching` (`k = 1`).
2. **Repaired Lemma 28, Theorem 3, `AC⁰` Circuit Criticality, and Section 9 Monotonicity Refutation (`Section 2`):**
   - `rossman19_lemma28_depth1_serial`: airtight deterministic coordinate-by-coordinate proof of the
     `(2 p)^s` depth-1 serial switching bound without any disjoint-variables assumption, plus
     `rossman19_lemma28_disjoint_claim_refutation`.
   - `rossman19_theorem3_regular_formula_criticality`: repaired criticality bound
     `8 * (8 e²)^d ((1 / d) ln s + 1)^d` for every depth-`(d + 1)` size-`s` regular formula,
     together with `rossman19_theorem3_one_eighth_and_crossover_witness` (`1 / 8` chain-product
     witness and `60^d` vs `8 (8 e²)^d` crossover between `d ≤ 139` and `d = 140`).
   - `deMorganAC0_criticality_bound`: compiling arbitrary well-formed `DeMorganAC0` circuits of
     depth `≤ d + 1` and size `s` into regular formulas of size `s^d` yields
     `8 * (8 e²)^d (ln s + 1)^d`-criticality.
   - `rossman19_sec9_monotonicity_refutation`: concrete `7 < 8` witness and infinite family
     `|T(F_m)| = 2^m + 3 < 2^{m + 1} = |T(F_m ↾ {x₀ ↦ 0})|` (`m ≥ 2`) refuting the omitted
     monotonicity claim in Section 9 (which is therefore honestly scoped out).
-/

set_option autoImplicit false

namespace PNP.Rossman19RegularFormulaCriticalityTheorem

open scoped BigOperators
open PNP.Boppana97AverageSensitivityCore
open PNP.Boppana97DNFInfluenceBoundCore
open PNP.Boppana97AC0AvgSensTheorem
open PNP.Rossman19CriticalityCore
open PNP.Rossman19SizeDNFSwitchingAndAvgSensCore
open PNP.Rossman19CriticalityDTSizeCore
open PNP.Rossman19CanonicalTreeUnpackCore

/-! ## Section 1: Depth-`d` Serial and Single-Formula Switching Lemmas (`Props. 25 & 27`) -/

/-- Inductive serial switching bound hypothesis at depth `d` over subformula predicate `Psub`. -/
def SerialSwitchingHyp {n d : ℕ} (Psub : RegFormula n d → Prop) (ps : Fin d → ℝ) : Prop :=
  ∀ subSteps : List (SerialStep n d),
    (∀ st ∈ subSteps, Psub st.formula) →
    SerialStepsValid d subSteps 0 →
    chainProb ps (fun δs => ∃ αs, SerialSat δs [] subSteps αs) ≤
      (1 / (2 * Real.exp 1)) ^ (subSteps.map (·.branchBits.length)).sum

/-- Helper: assignments agreeing with a key-unique ordered restriction `P` have count `2^(n - P.length)`. -/
private theorem card_ordAgrees_nodup {n : ℕ} (P : OrdRestr n) (hnd : (P.map Prod.fst).Nodup) :
    (Finset.univ.filter (fun y : Fin n → Bool => ordAgrees P y)).card = 2 ^ (n - P.length) := by
  let target : Fin n → Bool := fun v =>
    match P.find? (fun p => decide (p.1 = v)) with
    | some p => p.2
    | none => false
  have hmem_target : ∀ (l : OrdRestr n), (l.map Prod.fst).Nodup → ∀ p ∈ l,
      (l.find? (fun q => decide (q.1 = p.1))).elim false Prod.snd = p.2 := by
    intro l
    induction l with
    | nil => intro _ p hp; cases hp
    | cons h t ih =>
        intro hl p hp
        simp only [List.map_cons, List.nodup_cons] at hl
        rcases List.mem_cons.mp hp with rfl | hp'
        · simp
        · have hne : p.1 ≠ h.1 := fun he => hl.1 (List.mem_map.mpr ⟨p, hp', he⟩)
          simp [hne.symm]
          exact ih hl.2 p hp'
  have hiff : ∀ y : Fin n → Bool, ordAgrees P y ↔ ∀ v ∈ ordDom P, y v = target v := by
    intro y
    constructor
    · intro hy v hv
      have hm : ∃ p ∈ P, p.1 = v := by
        simpa [ordDom, List.mem_map] using hv
      obtain ⟨p, hp, rfl⟩ := hm
      have ht : target p.1 = p.2 := by
        have h1 := hmem_target P hnd p hp
        dsimp only [target]
        cases hf : P.find? (fun q => decide (q.1 = p.1)) with
        | none => exact absurd (by simp) (List.find?_eq_none.mp hf p hp)
        | some q => rw [hf] at h1; exact h1
      rw [ht]; exact hy p hp
    · intro hy p hp
      have hv : p.1 ∈ ordDom P := List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)
      have ht : target p.1 = p.2 := by
        have h1 := hmem_target P hnd p hp
        dsimp only [target]
        cases hf : P.find? (fun q => decide (q.1 = p.1)) with
        | none => exact absurd (by simp) (List.find?_eq_none.mp hf p hp)
        | some q => rw [hf] at h1; exact h1
      rw [← ht]; exact hy p.1 hv
  have hcard_dom : (ordDom P).card = P.length := by
    unfold ordDom
    rw [List.toFinset_card_of_nodup hnd, List.length_map]
  let e : {y : Fin n → Bool // ordAgrees P y} ≃ ({v : Fin n // v ∉ ordDom P} → Bool) :=
    { toFun := fun ⟨y, _⟩ ⟨v, _⟩ => y v
      invFun := fun g =>
        ⟨fun v => if hv : v ∈ ordDom P then target v else g ⟨v, hv⟩,
          (hiff _).mpr (fun v hv => by simp [hv])⟩
      left_inv := fun ⟨y, hy⟩ => by
        apply Subtype.ext; funext v
        by_cases hv : v ∈ ordDom P
        · simp [hv, (hiff y).mp hy v hv]
        · simp [hv]
      right_inv := fun g => by funext ⟨v, hv⟩; simp [hv] }
  have hc := Fintype.card_congr e
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_coe,
    Fintype.card_fin, hcard_dom] at hc
  simpa [Fintype.card_subtype] using hc

/-- Uniqueness of `(b, β)` along a valid `CanonTree` matching assignment `x`. -/
theorem CanonTree.Valid.follow_uniq_on_assign {n d : ℕ} :
    ∀ {τ : CanonTree n} {ρ : Restriction n} {F : RegFormula n d} (x : Fin n → Bool)
      {b₁ b₂ : List Bool} {β₁ β₂ : OrdRestr n},
      τ.Valid ρ F →
      τ.follow b₁ = some β₁ → ordAgrees β₁ x →
      τ.follow b₂ = some β₂ → ordAgrees β₂ x →
      b₁ = b₂ ∧ β₁ = β₂
  | .leaf, _, _, _, [], [], _, _, _, hf1, _, hf2, _ => by
      simp only [CanonTree.follow, Option.some.injEq] at hf1 hf2
      exact ⟨rfl, hf1.symm.trans hf2⟩
  | .leaf, _, _, _, [], _ :: _, _, _, _, _, _, hf2, _ => by simp [CanonTree.follow] at hf2
  | .leaf, _, _, _, _ :: _, _, _, _, _, hf1, _, _, _ => by simp [CanonTree.follow] at hf1
  | .fix v val next, _, _, x, b₁, b₂, β₁, β₂, ⟨_, _, hnext⟩, hf1, ha1, hf2, ha2 => by
      simp only [CanonTree.follow, Option.map_eq_some_iff] at hf1 hf2
      obtain ⟨β₁', hβ₁', rfl⟩ := hf1
      obtain ⟨β₂', hβ₂', rfl⟩ := hf2
      have h1 := fun p hp => ha1 p (List.mem_cons_of_mem _ hp)
      have h2 := fun p hp => ha2 p (List.mem_cons_of_mem _ hp)
      obtain ⟨hb, hβ⟩ := CanonTree.Valid.follow_uniq_on_assign x hnext hβ₁' h1 hβ₂' h2
      exact ⟨hb, congrArg ((v, val) :: ·) hβ⟩
  | .branch _ _ _, _, _, _, [], _, _, _, _, hf1, _, _, _ => by simp [CanonTree.follow] at hf1
  | .branch _ _ _, _, _, _, _ :: _, [], _, _, _, _, _, hf2, _ => by simp [CanonTree.follow] at hf2
  | .branch v lo hi, _, _, x, u₁ :: r₁, u₂ :: r₂, β₁, β₂, ⟨_, _, hlo, hhi⟩,
      hf1, ha1, hf2, ha2 => by
      have extract1 : ∀ u r β (hf : (CanonTree.branch v lo hi).follow (u :: r) = some β),
          ordAgrees β x → x v = u ∧ ∃ β',
            (if u then hi else lo).follow r = some β' ∧ β = (v, u) :: β' ∧ ordAgrees β' x := by
        intro u r β hf ha
        cases u <;> simp only [CanonTree.follow, Option.map_eq_some_iff] at hf
        · obtain ⟨β', hβ', rfl⟩ := hf
          exact ⟨ha (v, false) List.mem_cons_self, β', hβ', rfl,
            fun p hp => ha p (List.mem_cons_of_mem _ hp)⟩
        · obtain ⟨β', hβ', rfl⟩ := hf
          exact ⟨ha (v, true) List.mem_cons_self, β', hβ', rfl,
            fun p hp => ha p (List.mem_cons_of_mem _ hp)⟩
      obtain ⟨hx1, β₁', hfol1, rfl, ha1'⟩ := extract1 u₁ r₁ β₁ hf1 ha1
      obtain ⟨hx2, β₂', hfol2, rfl, ha2'⟩ := extract1 u₂ r₂ β₂ hf2 ha2
      have hu : u₁ = u₂ := hx1.symm.trans hx2
      subst hu
      cases u₁
      · obtain ⟨hr, hβ'⟩ := CanonTree.Valid.follow_uniq_on_assign x hlo hfol1 ha1' hfol2 ha2'
        exact ⟨congrArg (false :: ·) hr, congrArg ((v, false) :: ·) hβ'⟩
      · obtain ⟨hr, hβ'⟩ := CanonTree.Valid.follow_uniq_on_assign x hhi hfol1 ha1' hfol2 ha2'
        exact ⟨congrArg (true :: ·) hr, congrArg ((v, true) :: ·) hβ'⟩

/-- Compute the unique `β` (`Option`) for one flat slot/choice under `Fin.init δs`. -/
def flatStepEval {n d : ℕ} (δs_prev : RestrChain n d) (βAcc : OrdRestr n) (bAcc qAcc : List Bool)
    (sl : FlatSlot n d) (ch : FlatChoice) : Option (OrdRestr n) :=
  if hl : ch.idx < sl.cs.length then
    let γ := ordOverwrite (stars (chainCum δs_prev)) βAcc (mergeBits bAcc qAcc sl.effPrefix)
    let G := (sl.cs[ch.idx]'hl).restrict (ordToRestr γ)
    (canonTree δs_prev G).follow ch.b
  else none

/-- Ordered `(v, b)` pairs of `Stars(δ_d)` variables queried along `(slots, choices)`,
computed purely from `(δs_prev, slots, choices)` without depending on `δ_d` or `y`. -/
def flatStarPairs {n d : ℕ} (δs_prev : RestrChain n d) :
    OrdRestr n → List Bool → List Bool → List (FlatSlot n d) → List FlatChoice → OrdRestr n
  | _, _, _, [], _ => []
  | _, _, _, _, [] => []
  | βAcc, bAcc, qAcc, sl :: sRest, ch :: cRest =>
      match flatStepEval δs_prev βAcc bAcc qAcc sl ch with
      | none => []
      | some β =>
          let filt := ((ordFilter (stars (chainCum δs_prev)) β).zip ch.q).filter (·.2)
          filt.map (·.1) ++
            flatStarPairs δs_prev (βAcc ++ β) (bAcc ++ ch.b) (qAcc ++ ch.q) sRest cRest

/-- Complete-input matching predicate `(i')–(iv')` of Rossman Proposition 27 (independent of `δ_d`). -/
def FlatMatchInput {n d : ℕ} (δs_prev : RestrChain n d) (x : Fin n → Bool) :
    OrdRestr n → List Bool → List Bool → List (FlatSlot n d) → List FlatChoice → Prop
  | _, _, _, [], [] => True
  | βAcc, bAcc, qAcc, sl :: sRest, ch :: cRest =>
      ∃ (hl : ch.idx < sl.cs.length) (β : OrdRestr n),
        let γ := ordOverwrite (stars (chainCum δs_prev)) βAcc
          (mergeBits bAcc qAcc sl.effPrefix)
        let G := (sl.cs[ch.idx]'hl).restrict (ordToRestr γ)
        (∀ j : Fin sl.cs.length, j.val < ch.idx →
          ((sl.cs[j.val]'(j.isLt)).restrict (ordToRestr γ)).eval x = !sl.isOr) ∧
        G.eval x = sl.isOr ∧
        (canonTree δs_prev G).follow ch.b = some β ∧
        ordAgrees β x ∧
        (β.map Prod.fst).Nodup ∧
        ordDom β ⊆ G.supp ∧
        ch.t = (ordFilter (stars (chainCum δs_prev)) β).length ∧
        1 ≤ ch.t ∧ ch.t ≤ n ∧
        ch.b ∈ boolLists ch.t ∧
        ch.q ∈ boolListsCard ch.t sl.sSub ∧
        FlatMatchInput δs_prev x (βAcc ++ β) (bAcc ++ ch.b) (qAcc ++ ch.q) sRest cRest
  | _, _, _, _, _ => False

/-- Probabilistic expectation `μ(slots, choices)` over `(δ₁..δ_{d-1}, x)`. -/
noncomputable def muFlat {n d : ℕ} (ps_prev : Fin d → ℝ) (slots : List (FlatSlot n d))
    (choices : List FlatChoice) : ℝ :=
  by classical exact
    chainExpect ps_prev (fun δs_prev =>
      (2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool,
        if FlatMatchInput δs_prev (completeAssign (chainCum δs_prev) x) [] [] [] slots choices
          then 1 else 0)

/-- `muFlat` is always nonnegative when `∀ i, ps_prev i ∈ [0, 1]`. -/
theorem muFlat_nonneg {n d : ℕ} {ps_prev : Fin d → ℝ}
    (h0 : ∀ i, 0 ≤ ps_prev i) (h1 : ∀ i, ps_prev i ≤ 1)
    (slots : List (FlatSlot n d)) (choices : List FlatChoice) :
    0 ≤ muFlat ps_prev slots choices := by
  classical
  unfold muFlat chainExpect
  apply Finset.sum_nonneg; intro δs_prev _
  refine mul_nonneg (chainPMF_nonneg h0 h1 δs_prev) ?_
  refine mul_nonneg (by positivity) (Finset.sum_nonneg (fun x _ => by split_ifs <;> norm_num))

/-- Helper: connecting `FlatMatchRestr (Fin.snoc δs_prev δ_d)` to `flatStarPairs` properties and
`FlatMatchInput` on `completeAssign (chainCum (Fin.snoc δs_prev δ_d)) y`. -/
private theorem flatMatchRestr_starPairs_and_input {n d : ℕ} (δs_prev : RestrChain n d)
    (δ_d : Restriction n) :
    ∀ (slots : List (FlatSlot n d)) (choices : List FlatChoice) (βAcc : OrdRestr n)
      (bAcc qAcc : List Bool),
      FlatMatchRestr (Fin.snoc δs_prev δ_d) βAcc bAcc qAcc slots choices →
      (let P := flatStarPairs δs_prev βAcc bAcc qAcc slots choices
       P.length = (slots.map (·.sSub)).sum ∧
       (P.map Prod.fst).Nodup ∧
       ordDom P ⊆ stars δ_d ∧
       Disjoint (ordDom P) (ordDom βAcc) ∧
       (∀ y : Fin n → Bool,
         ordAgrees βAcc (completeAssign (chainCum (Fin.snoc δs_prev δ_d)) y) →
         ordAgrees P y →
         FlatMatchInput δs_prev (completeAssign (chainCum (Fin.snoc δs_prev δ_d)) y)
           βAcc bAcc qAcc slots choices))
  | [], [], _, _, _, _ => by
      simp [flatStarPairs, FlatMatchInput, ordDom]
  | [], _ :: _, _, _, _, h => by cases h
  | _ :: _, [], _, _, _, h => by cases h
  | sl :: sRest, ch :: cRest, βAcc, bAcc, qAcc, hflat => by
      rcases hflat with ⟨hl, β, hbef, hne, hfol, hcd_β, hnd_β, hdom_β, hconst, ht_eq,
        ht1, htn, hb_mem, hq_eq, hq_mem, hrest⟩
      have hinit : @Fin.init d (fun _ => Restriction n) (Fin.snoc δs_prev δ_d) = δs_prev := by
        funext i; simp
      rw [hinit] at hfol hdom_β hconst ht_eq hq_eq
      have heval : flatStepEval δs_prev βAcc bAcc qAcc sl ch = some β := by
        simp only [flatStepEval, hl, ↓reduceDIte]
        exact hfol
      have hq_pair := mem_boolListsCard.mp hq_mem
      have hfilt_len : (ordFilter (stars (chainCum δs_prev)) β).length = ch.q.length := by
        rw [← ht_eq, hq_pair.1]
      have hsub_zip : ∀ (l : OrdRestr n) (q : List Bool),
          l.length = q.length →
          ((l.zip q).filter (·.2)).map (·.1) = l.filter (fun p => true) ∨ True := fun _ _ _ => Or.inr trivial
      have hnd_filt : ((ordFilter (stars (chainCum δs_prev)) β).map Prod.fst).Nodup :=
        hnd_β.sublist (List.Sublist.map _ List.filter_sublist)
      have hsub_β : ∀ p ∈ (((ordFilter (stars (chainCum δs_prev)) β).zip ch.q).filter (·.2)).map (·.1),
          p ∈ β ∧ p.1 ∈ stars (chainCum δs_prev) ∧ p.1 ∈ stars δ_d := by
        intro p hp
        obtain ⟨⟨p', b'⟩, hmem_zip, hpeq⟩ := List.mem_map.mp hp
        dsimp only at hpeq
        subst hpeq
        have hfb := List.mem_filter.mp hmem_zip
        have hbtrue : b' = true := hfb.2
        subst hbtrue
        have hin : p' ∈ ordFilter (stars (chainCum δs_prev)) β := (List.of_mem_zip hfb.1).1
        have hdom_in : p' ∈ β ∧ p'.1 ∈ stars (chainCum δs_prev) := by
          simpa [ordFilter] using hin
        have hidx : ∃ i : ℕ, ∃ hi : i < (ordFilter (stars (chainCum δs_prev)) β).length,
            (ordFilter (stars (chainCum δs_prev)) β)[i]'hi = p' ∧
            ch.q[i]'(hfilt_len ▸ hi) = true := by
          obtain ⟨i, hi_zip, hpair⟩ := (List.mem_iff_getElem).mp hfb.1
          have hi1 : i < (ordFilter (stars (chainCum δs_prev)) β).length := by
            simp only [List.length_zip] at hi_zip; omega
          simp only [List.getElem_zip] at hpair
          exact ⟨i, hi1, (Prod.ext_iff.mp hpair).1, (Prod.ext_iff.mp hpair).2⟩
        obtain ⟨i, hi, hgetp, hgetq⟩ := hidx
        have hqi := congrArg (fun l : List Bool => l[i]?) hq_eq
        simp only [List.getElem?_eq_getElem (hfilt_len ▸ hi), List.getElem?_map,
          List.getElem?_eq_getElem hi, Option.map_some, Option.some.injEq] at hqi
        rw [hgetq, hgetp] at hqi
        have hst_cum : p'.1 ∈ stars (chainCum (Fin.snoc δs_prev δ_d)) := by
          symm at hqi; exact of_decide_eq_true hqi
        have hnone_cum := (Finset.mem_filter.mp hst_cum).2
        simp only [chainCum, Fin.snoc_last, refineRestr] at hnone_cum
        rw [hinit] at hnone_cum
        have hnone_d : δ_d p'.1 = none := by
          cases hprev : chainCum δs_prev p'.1 with
          | some _ => rw [hprev] at hnone_cum; cases hnone_cum
          | none => simpa [hprev] using hnone_cum
        exact ⟨hdom_in.1, hdom_in.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnone_d⟩⟩
      let cur := (((ordFilter (stars (chainCum δs_prev)) β).zip ch.q).filter (·.2)).map (·.1)
      have hcur_len : cur.length = sl.sSub := by
        dsimp only [cur]
        rw [List.length_map]
        have hcnt : ∀ (l : OrdRestr n) (q : List Bool), l.length = q.length →
            ((l.zip q).filter (·.2)).length = q.count true := by
          intro l
          induction l with
          | nil => intro q hq; cases q <;> simp at hq ⊢
          | cons a t ih =>
              intro q hq; cases q with
              | nil => simp at hq
              | cons b0 bs =>
                  simp only [List.zip_cons_cons, List.filter_cons, List.count_cons]
                  cases b0 <;> simp [ih bs (by simpa using hq)]
        rw [hcnt _ _ hfilt_len, hq_pair.2]
      have hcur_sub_β : cur.Sublist (ordFilter (stars (chainCum δs_prev)) β) := by
        dsimp only [cur]
        have h1 : ∀ (l : OrdRestr n) (q : List Bool),
            ((l.zip q).filter (·.2)).map (·.1) |>.Sublist l := by
          intro l
          induction l with
          | nil => intro q; simp
          | cons a t ih =>
              intro q; cases q with
              | nil => simp
              | cons b0 bs =>
                  simp only [List.zip_cons_cons, List.filter_cons]
                  cases b0
                  · simp; exact (ih bs).trans (List.sublist_cons_self _ _)
                  · simp [ih bs]
        exact h1 _ _
      have hcur_nd : (cur.map Prod.fst).Nodup :=
        hnd_filt.sublist (List.Sublist.map _ hcur_sub_β)
      have hcur_dom_β : ordDom cur ⊆ ordDom β := by
        intro w hw; simp only [ordDom, List.mem_toFinset, List.mem_map] at hw ⊢
        obtain ⟨p, hp, rfl⟩ := hw; exact ⟨p, (hsub_β p hp).1, rfl⟩
      have hdisj_β_acc : Disjoint (ordDom β) (ordDom βAcc) := by
        rw [Finset.disjoint_left]; intro w hw1 hw2
        have hg := hdom_β hw1
        rw [RegFormula.supp_restrict, restrDom_ordToRestr, ordDom_ordOverwrite,
          Finset.mem_sdiff] at hg
        exact hg.2 hw2
      obtain ⟨ih_len, ih_nd, ih_dom, ih_disj, ih_imp⟩ :=
        flatMatchRestr_starPairs_and_input δs_prev δ_d sRest cRest
          (βAcc ++ β) (bAcc ++ ch.b) (qAcc ++ ch.q) hrest
      have hdisj_tail_cur : Disjoint (ordDom (flatStarPairs δs_prev (βAcc ++ β) (bAcc ++ ch.b)
          (qAcc ++ ch.q) sRest cRest)) (ordDom cur) := by
        apply Finset.disjoint_of_subset_right (Finset.Subset.trans hcur_dom_β
          (by intro w hw; simp [ordDom]; exact Or.inr (by simpa [ordDom] using hw))) ih_disj
      dsimp only
      have hpair_eq : flatStarPairs δs_prev βAcc bAcc qAcc (sl :: sRest) (ch :: cRest) =
          cur ++ flatStarPairs δs_prev (βAcc ++ β) (bAcc ++ ch.b) (qAcc ++ ch.q) sRest cRest := by
        simp only [flatStarPairs, heval, cur]
      rw [hpair_eq]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp only [List.length_append, List.map_cons, List.sum_cons, hcur_len, ih_len]
      · simp only [List.map_append]
        rw [List.nodup_append]
        refine ⟨hcur_nd, ih_nd, fun w hw1 b hb heq => ?_⟩
        subst heq
        exact Finset.disjoint_right.mp hdisj_tail_cur
          (List.mem_toFinset.mpr hw1) (List.mem_toFinset.mpr hb)
      · intro w hw
        simp only [ordDom, List.map_append, List.toFinset_append, Finset.mem_union] at hw
        rcases hw with hw1 | hw2
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw1)
          exact (hsub_β p hp).2.2
        · exact ih_dom hw2
      · rw [ordDom, List.map_append, List.toFinset_append, Finset.disjoint_union_left]
        refine ⟨Finset.disjoint_of_subset_left hcur_dom_β hdisj_β_acc, ?_⟩
        exact Finset.disjoint_of_subset_right
          (fun w hw => by simp [ordDom]; exact Or.inl (by simpa [ordDom] using hw)) ih_disj
      · intro y hacc hy
        have hcur_ag : ordAgrees cur y := fun p hp => hy p (List.mem_append_left _ hp)
        have htail_ag : ordAgrees
            (flatStarPairs δs_prev (βAcc ++ β) (bAcc ++ ch.b) (qAcc ++ ch.q) sRest cRest) y :=
          fun p hp => hy p (List.mem_append_right _ hp)
        have hβ_ag : ordAgrees β (completeAssign (chainCum (Fin.snoc δs_prev δ_d)) y) := by
          intro p hp
          cases hcum : chainCum (Fin.snoc δs_prev δ_d) p.1 with
          | some b' =>
              have hp' := hcd_β p hp b' hcum
              simp [completeAssign, hcum, hp']
          | none =>
              have hp_st : p.1 ∈ stars (chainCum (Fin.snoc δs_prev δ_d)) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcum⟩
              have hp_prev : p.1 ∈ stars (chainCum δs_prev) :=
                by simpa [hinit] using stars_chainCum_subset_init (Fin.snoc δs_prev δ_d) hp_st
              have hfilt_mem : p ∈ ordFilter (stars (chainCum δs_prev)) β := by
                simp [ordFilter, hp, hp_prev]
              obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hfilt_mem
              have hqi := congrArg (fun l : List Bool => l[i]?) hq_eq
              simp only [List.getElem?_eq_getElem (hfilt_len ▸ hi), List.getElem?_map,
                List.getElem?_eq_getElem hi, Option.map_some, Option.some.injEq] at hqi
              have hst_dec : decide (p.1 ∈ stars (chainCum (Fin.snoc δs_prev δ_d))) = true :=
                decide_eq_true hp_st
              rw [hget, hst_dec] at hqi
              have hp_cur : p ∈ cur := by
                dsimp only [cur]
                refine List.mem_map.mpr ⟨(p, true), List.mem_filter.mpr ⟨?_, rfl⟩, rfl⟩
                refine List.mem_iff_getElem.mpr ⟨i, by simp only [List.length_zip, ← hfilt_len, min_self]; exact hi, ?_⟩
                simp [List.getElem_zip, hget, hqi]
              simp [completeAssign, hcum, hcur_ag p hp_cur]
        have hacc_next : ordAgrees (βAcc ++ β)
            (completeAssign (chainCum (Fin.snoc δs_prev δ_d)) y) :=
          fun p hp => by rcases List.mem_append.mp hp with hp1 | hp2 <;> [exact hacc p hp1; exact hβ_ag p hp2]
        refine ⟨hl, β, ?_, ?_, hfol, hβ_ag, hnd_β, hdom_β, ht_eq, ht1, htn, hb_mem, hq_mem,
          ih_imp y hacc_next htail_ag⟩
        · intro j hj
          have h1 := hbef j hj y
          simpa [hinit, restrictBool] using h1
        · let x := completeAssign (chainCum (Fin.snoc δs_prev δ_d)) y
          have hx_prev : completeAssign (chainCum δs_prev) x = x := by
            funext i
            cases hpi : chainCum δs_prev i with
            | none => simp [completeAssign, hpi]
            | some b' =>
                have hci : chainCum (Fin.snoc δs_prev δ_d) i = some b' := by
                  simp [chainCum, refineRestr, hpi]
                simp [x, completeAssign, hpi, hci]
          have hx_ord : completeAssign (ordToRestr β) x = x := by
            funext i
            cases hβi : ordToRestr β i with
            | none => simp [completeAssign, hβi]
            | some b' =>
                have hm := mem_of_ordToRestr_eq_some β i b' hβi
                simp only [completeAssign, hβi]
                exact (hβ_ag (i, b') hm).symm
          have hx_ref : completeAssign (refineRestr (chainCum δs_prev) (ordToRestr β)) x = x := by
            rw [completeAssign_refineRestr, hx_ord, hx_prev]
          have hcz := hconst x
          rw [restrictBool, hx_ref] at hcz
          exact hcz

/-- Per-`(slots, choices)` coupling bound for Proposition 27:
`chainProb ps (FlatMatchRestr) ≤ (2 * p)^s * muFlat (Fin.init ps) slots choices`. -/
theorem chainProb_flatMatchRestr_le {n d : ℕ} (ps : Fin (d + 1) → ℝ)
    (h0 : ∀ i, 0 ≤ ps i) (h1 : ∀ i, ps i ≤ 1)
    (slots : List (FlatSlot n d)) (choices : List FlatChoice) :
    chainProb ps (fun δs => FlatMatchRestr δs [] [] [] slots choices) ≤
      (2 * ps (Fin.last d)) ^ (slots.map (·.sSub)).sum *
        muFlat (Fin.init ps) slots choices := by
  classical
  let s := (slots.map (·.sSub)).sum
  let p := ps (Fin.last d)
  have hp0 : 0 ≤ p := h0 (Fin.last d)
  have hp1 : p ≤ 1 := h1 (Fin.last d)
  have hprob_eq :
      chainProb ps (fun δs => FlatMatchRestr δs [] [] [] slots choices) =
        chainExpect ps (fun δs => if FlatMatchRestr δs [] [] [] slots choices then 1 else 0) := by
    unfold chainProb chainExpect
    exact Finset.sum_congr rfl (fun δs _ => by
      by_cases hE : FlatMatchRestr δs [] [] [] slots choices <;> simp [hE])
  rw [hprob_eq, chainExpect_succ]
  unfold muFlat chainExpect
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum; intro δs_prev _
  rw [← mul_assoc, mul_comm ((2 * p) ^ s), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (chainPMF_nonneg (fun i => h0 i.castSucc) (fun i => h1 i.castSucc) δs_prev)
  let P := flatStarPairs δs_prev [] [] [] slots choices
  have hind :=
    restrict_completeAssign_independent p
      (fun S => P.length = s ∧ (P.map Prod.fst).Nodup ∧ ordDom P ⊆ S)
      (fun z => FlatMatchInput δs_prev (completeAssign (chainCum δs_prev) z) [] [] [] slots choices)
  have hdom_prob :
      restrictProb p (fun ρ => P.length = s ∧ (P.map Prod.fst).Nodup ∧ ordDom P ⊆ stars ρ) ≤
        p ^ s := by
    by_cases hcond : P.length = s ∧ (P.map Prod.fst).Nodup
    · have hsub : restrictProb p (fun ρ => P.length = s ∧ (P.map Prod.fst).Nodup ∧ ordDom P ⊆ stars ρ) =
          restrictProb p (fun ρ => ordDom P ⊆ stars ρ) := by
        unfold restrictProb; apply Finset.sum_congr rfl; intro ρ _; simp [hcond]
      rw [hsub, restrictProb_subset_stars]
      have hcard : (ordDom P).card = s := by
        unfold ordDom; rw [List.toFinset_card_of_nodup hcond.2, List.length_map, hcond.1]
      rw [hcard]
    · have h0' : restrictProb p (fun ρ => P.length = s ∧ (P.map Prod.fst).Nodup ∧ ordDom P ⊆ stars ρ) = 0 := by
        unfold restrictProb; apply Finset.sum_eq_zero; intro ρ _
        have hfalse : ¬ (P.length = s ∧ (P.map Prod.fst).Nodup ∧ ordDom P ⊆ stars ρ) :=
          fun h => hcond ⟨h.1, h.2.1⟩
        simp [hfalse]
      rw [h0']; positivity
  have h2s_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ s := by positivity
  have hterm_le :
      ∑ δ_d : Restriction n, restrictPMF p δ_d *
          (if FlatMatchRestr (Fin.snoc δs_prev δ_d) [] [] [] slots choices then (1 : ℝ) else 0) ≤
        (2 : ℝ) ^ s * ∑ δ_d : Restriction n, restrictPMF p δ_d *
          ((2 : ℝ)⁻¹ ^ n * ∑ y : Fin n → Bool,
            if (P.length = s ∧ (P.map Prod.fst).Nodup ∧ ordDom P ⊆ stars δ_d) ∧
                FlatMatchInput δs_prev (completeAssign (chainCum δs_prev) (completeAssign δ_d y))
                  [] [] [] slots choices
              then (1 : ℝ) else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro δ_d _
    by_cases hfl : FlatMatchRestr (Fin.snoc δs_prev δ_d) [] [] [] slots choices
    · rw [ite_eq_left hfl, mul_one, ← mul_assoc, mul_comm ((2 : ℝ) ^ s), mul_assoc]
      refine le_mul_of_one_le_right (restrictPMF_nonneg hp0 hp1 δ_d) ?_
      obtain ⟨hPlen, hPnd, hPdom, _, hPimp⟩ :=
        flatMatchRestr_starPairs_and_input δs_prev δ_d slots choices [] [] [] hfl
      have hPs : P.length ≤ n := by
        have h1 : (ordDom P).card ≤ n := (Finset.card_le_univ _).trans (by simp)
        unfold ordDom at h1
        rwa [List.toFinset_card_of_nodup hPnd, List.length_map] at h1
      have hsub_y :
          Finset.univ.filter (fun y : Fin n → Bool => ordAgrees P y) ⊆
            Finset.univ.filter (fun y : Fin n → Bool =>
              (P.length = s ∧ (P.map Prod.fst).Nodup ∧ ordDom P ⊆ stars δ_d) ∧
                FlatMatchInput δs_prev (completeAssign (chainCum δs_prev) (completeAssign δ_d y))
                  [] [] [] slots choices) := by
        intro y hy
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨hPlen, hPnd, hPdom⟩, ?_⟩⟩
        have hcomp : completeAssign (chainCum δs_prev) (completeAssign δ_d y) =
            completeAssign (chainCum (Fin.snoc δs_prev δ_d)) y := by
          rw [← completeAssign_refineRestr]; simp [chainCum]
        rw [hcomp]
        exact hPimp y (fun _ hp => by cases hp) (Finset.mem_filter.mp hy).2
      have hcard_y :
          (2 : ℝ) ^ (n - s) ≤
            ((Finset.univ.filter (fun y : Fin n → Bool =>
              (P.length = s ∧ (P.map Prod.fst).Nodup ∧ ordDom P ⊆ stars δ_d) ∧
                FlatMatchInput δs_prev (completeAssign (chainCum δs_prev) (completeAssign δ_d y))
                  [] [] [] slots choices)).card : ℝ) := by
        have hc := card_ordAgrees_nodup P hPnd
        rw [hPlen] at hc
        exact_mod_cast hc.symm ▸ Finset.card_le_card hsub_y
      rw [← Finset.sum_boole] at hcard_y
      calc
        (1 : ℝ) = (2 : ℝ) ^ s * ((2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ (n - s)) := by
              have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
              have hsn : s ≤ n := by change (slots.map (·.sSub)).sum ≤ n; rw [← hPlen]; exact hPs
              have hsplit : (2 : ℝ) ^ s * (2 : ℝ) ^ (n - s) = (2 : ℝ) ^ n := by
                rw [← pow_add, Nat.add_sub_cancel' hsn]
              rw [inv_pow]
              field_simp [ne_of_gt h2n]
              exact hsplit.symm
        _ ≤ (2 : ℝ) ^ s * ((2 : ℝ)⁻¹ ^ n * ∑ y : Fin n → Bool,
              if (P.length = s ∧ (P.map Prod.fst).Nodup ∧ ordDom P ⊆ stars δ_d) ∧
                  FlatMatchInput δs_prev (completeAssign (chainCum δs_prev) (completeAssign δ_d y))
                    [] [] [] slots choices
                then (1 : ℝ) else 0) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcard_y (by positivity)) h2s_nonneg
    · rw [ite_eq_right hfl, mul_zero]
      refine mul_nonneg h2s_nonneg (mul_nonneg (restrictPMF_nonneg hp0 hp1 δ_d) ?_)
      refine mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))
  calc
    ∑ δ_d : Restriction n, restrictPMF p δ_d *
        (if FlatMatchRestr (Fin.snoc δs_prev δ_d) [] [] [] slots choices then 1 else 0)
        ≤ (2 : ℝ) ^ s * (restrictProb p (fun ρ => P.length = s ∧ (P.map Prod.fst).Nodup ∧ ordDom P ⊆ stars ρ) *
            ((2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool,
              if FlatMatchInput δs_prev (completeAssign (chainCum δs_prev) x) [] [] [] slots choices
                then 1 else 0)) := by
          rw [← hind]; exact hterm_le
    _ ≤ (2 : ℝ) ^ s * (p ^ s * ((2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool,
            if FlatMatchInput δs_prev (completeAssign (chainCum δs_prev) x) [] [] [] slots choices
              then 1 else 0)) := by
          apply mul_le_mul_of_nonneg_left _ h2s_nonneg
          exact mul_le_mul_of_nonneg_right hdom_prob
            (mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)))
    _ = (2 * p) ^ s * ((2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool,
            if FlatMatchInput δs_prev (completeAssign (chainCum δs_prev) x) [] [] [] slots choices
              then 1 else 0) := by
          rw [mul_pow]; ring

/-- Helper: validity invariant on `effPrefix` lengths across `FlatSlot` lists. -/
private def FlatSlotsEffValid {n d : ℕ} : List (FlatSlot n d) → ℕ → Prop
  | [], _ => True
  | sl :: rest, acc =>
      1 ≤ sl.sSub ∧ sl.effPrefix.length = acc ∧ FlatSlotsEffValid rest (acc + sl.sSub)

/-- Helper: `splitStageSlots` preserves `FlatSlotsEffValid`. -/
private theorem splitStageSlots_effValid {n d : ℕ} (isOr : Bool) (cs : List (RegFormula n d)) :
    ∀ (sList : List ℕ) (remBits effPref : List Bool) (acc : ℕ),
      (∀ x ∈ sList, 1 ≤ x) → sList.sum = remBits.length → effPref.length = acc →
      FlatSlotsEffValid (splitStageSlots isOr cs sList remBits effPref) acc ∧
      ((splitStageSlots isOr cs sList remBits effPref).map (·.sSub)).sum = sList.sum
  | [], _, _, _, _, _, _ => by simp [splitStageSlots, FlatSlotsEffValid]
  | s0 :: sr, remBits, effPref, acc, hpos, hsum, heff => by
      have hs0 : 1 ≤ s0 := hpos s0 List.mem_cons_self
      have hsle : s0 ≤ remBits.length := by simp only [List.sum_cons] at hsum; omega
      have hdrop : sr.sum = (remBits.drop s0).length := by
        simp only [List.sum_cons] at hsum; simp [List.length_drop]; omega
      have htake_len : (remBits.take s0).length = s0 := List.length_take_of_le hsle
      have heff_next : (effPref ++ remBits.take s0).length = acc + s0 := by
        rw [List.length_append, heff, htake_len]
      obtain ⟨ihv, ihs⟩ :=
        splitStageSlots_effValid isOr cs sr (remBits.drop s0) (effPref ++ remBits.take s0)
          (acc + s0) (fun x hx => hpos x (List.mem_cons_of_mem _ hx)) hdrop heff_next
      refine ⟨⟨hs0, heff, ihv⟩, ?_⟩
      simp only [splitStageSlots, List.map_cons, List.sum_cons, ihs]

/-- Helper: appending two `FlatSlotsEffValid` sequences shifts the tail accumulator by the head sum. -/
private theorem flatSlotsEffValid_append {n d : ℕ} :
    ∀ (s₁ s₂ : List (FlatSlot n d)) (acc : ℕ),
      FlatSlotsEffValid s₁ acc →
      FlatSlotsEffValid s₂ (acc + (s₁.map (·.sSub)).sum) →
      FlatSlotsEffValid (s₁ ++ s₂) acc
  | [], s₂, acc, _, h2 => by simpa using h2
  | sl :: r₁, s₂, acc, ⟨hs, heff, hr₁⟩, h2 => by
      refine ⟨hs, heff, flatSlotsEffValid_append r₁ s₂ (acc + sl.sSub) hr₁ ?_⟩
      simpa [List.sum_cons, Nat.add_assoc] using h2

/-- Helper: `buildFlatSlots` preserves `FlatSlotsEffValid`. -/
private theorem buildFlatSlots_effValid {n d : ℕ} :
    ∀ (steps : List (SerialStep n (d + 1))) (part : List (List ℕ)) (acc : ℕ),
      part ∈ allStagePartitions steps →
      SerialStepsValid (d + 1) steps acc →
      FlatSlotsEffValid (buildFlatSlots steps part) acc
  | [], part, _, hp, _ => by
      simp only [allStagePartitions, Finset.mem_singleton] at hp; subst hp
      simp [buildFlatSlots, FlatSlotsEffValid]
  | st :: sRest, part, acc, hp, ⟨_, hpref, hvalr⟩ => by
      simp only [allStagePartitions, Finset.mem_biUnion, Finset.mem_image] at hp
      obtain ⟨sList, hsList, partR, hpartR, rfl⟩ := hp
      obtain ⟨hpos, hsum⟩ := mem_compositions_spec st.branchBits.length sList hsList
      obtain ⟨hv1, hs1⟩ :=
        splitStageSlots_effValid st.formula.1 st.formula.2 sList st.branchBits st.prefixBits
          acc hpos hsum hpref
      have hv2 := buildFlatSlots_effValid sRest partR (acc + st.branchBits.length) hpartR hvalr
      refine flatSlotsEffValid_append _ _ acc hv1 ?_
      simpa [hs1, hsum] using hv2

/-- Per-slot validity of `FlatChoice` against `FlatSlot`. -/
def FlatChoicesValid {n d : ℕ} : List (FlatSlot n d) → List FlatChoice → Prop
  | [], [] => True
  | sl :: sRest, ch :: cRest =>
      ch.idx < sl.cs.length ∧ 1 ≤ ch.t ∧ ch.t ≤ n ∧
      ch.b ∈ boolLists ch.t ∧ ch.q ∈ boolListsCard ch.t sl.sSub ∧
      FlatChoicesValid sRest cRest
  | _, _ => False

/-- Convert `(slots, choices)` into depth-`d` `SerialStep`s for the inductive switching hypothesis. -/
def flatToSubSteps {n d : ℕ} :
    List Bool → List Bool → List (FlatSlot n d) → List FlatChoice → List (SerialStep n d)
  | _, _, [], _ => []
  | _, _, _, [] => []
  | bAcc, qAcc, sl :: sRest, ch :: cRest =>
      if hl : ch.idx < sl.cs.length then
        ⟨sl.cs[ch.idx]'hl, ch.b, mergeBits bAcc qAcc sl.effPrefix⟩ ::
          flatToSubSteps (bAcc ++ ch.b) (qAcc ++ ch.q) sRest cRest
      else []

/-- Helper: properties of `flatToSubSteps` under valid slots and choices. -/
private theorem flatToSubSteps_props {n d : ℕ} {Psub : RegFormula n d → Prop} :
    ∀ (slots : List (FlatSlot n d)) (choices : List FlatChoice)
      (bAcc qAcc : List Bool) (accT accS : ℕ),
      bAcc.length = accT →
      qAcc.length = accT →
      qAcc.count true = accS →
      FlatSlotsEffValid slots accS →
      FlatChoicesValid slots choices →
      (∀ sl ∈ slots, ∀ c ∈ sl.cs, Psub c) →
      (∀ st ∈ flatToSubSteps bAcc qAcc slots choices, Psub st.formula) ∧
      SerialStepsValid d (flatToSubSteps bAcc qAcc slots choices) accT ∧
      ((flatToSubSteps bAcc qAcc slots choices).map (·.branchBits.length)).sum =
        (choices.map (·.t)).sum
  | [], [], _, _, _, _, _, _, _, _, _, _ => by simp [flatToSubSteps, SerialStepsValid]
  | [], _ :: _, _, _, _, _, _, _, _, _, hcv, _ => by cases hcv
  | _ :: _, [], _, _, _, _, _, _, _, _, hcv, _ => by cases hcv
  | sl :: sRest, ch :: cRest, bAcc, qAcc, accT, accS, hbA, hqA, hqcA,
      ⟨hsSub, heff, hsV⟩, ⟨hl, ht1, htn, hb_mem, hq_mem, hcv⟩, hP => by
      have hbl : ch.b.length = ch.t := (mem_boolLists.mp hb_mem)
      have hql : ch.q.length = ch.t := (mem_boolListsCard.mp hq_mem).1
      have hqc : ch.q.count true = sl.sSub := (mem_boolListsCard.mp hq_mem).2
      have hb_next : (bAcc ++ ch.b).length = accT + ch.t := by rw [List.length_append, hbA, hbl]
      have hq_next : (qAcc ++ ch.q).length = accT + ch.t := by rw [List.length_append, hqA, hql]
      have hqc_next : (qAcc ++ ch.q).count true = accS + sl.sSub := by
        rw [List.count_append, hqcA, hqc]
      obtain ⟨ihP, ihV, ihS⟩ :=
        flatToSubSteps_props sRest cRest (bAcc ++ ch.b) (qAcc ++ ch.q)
          (accT + ch.t) (accS + sl.sSub) hb_next hq_next hqc_next hsV hcv
          (fun s hs => hP s (List.mem_cons_of_mem _ hs))
      have hmer_len : (mergeBits bAcc qAcc sl.effPrefix).length = accT := by
        rw [length_mergeBits, hbA]
      have hchP : Psub (sl.cs[ch.idx]'hl) := hP sl List.mem_cons_self _ (List.getElem_mem hl)
      simp only [flatToSubSteps, hl, ↓reduceDIte]
      refine ⟨fun st hst => ?_, ⟨hbl ▸ ht1, hmer_len, by simpa [hbl] using ihV⟩, ?_⟩
      · rcases List.mem_cons.mp hst with rfl | hst'
        · exact hchP
        · exact ihP st hst'
      · simp only [List.map_cons, List.sum_cons, hbl, ihS]

/-- Compute concatenation of `(β_i)* = ordFilter (Stars(ρ_{d-1})) β_i` along `(slots, choices)`,
independent of `x`. -/
def flatAllBetaStars {n d : ℕ} (δs_prev : RestrChain n d) :
    OrdRestr n → List Bool → List Bool → List (FlatSlot n d) → List FlatChoice → OrdRestr n
  | _, _, _, [], _ => []
  | _, _, _, _, [] => []
  | βAcc, bAcc, qAcc, sl :: sRest, ch :: cRest =>
      match flatStepEval δs_prev βAcc bAcc qAcc sl ch with
      | none => []
      | some β =>
          ordFilter (stars (chainCum δs_prev)) β ++
            flatAllBetaStars δs_prev (βAcc ++ β) (bAcc ++ ch.b) (qAcc ++ ch.q) sRest cRest

/-- Helper: `FlatMatchInput δs_prev (completeAssign ρ_prev x)` implies `SerialSat` on
`flatToSubSteps` together with `Nodup` star-variable forcing on `flatAllBetaStars`. -/
private theorem flatMatchInput_to_subSteps_and_stars {n d : ℕ} (δs_prev : RestrChain n d)
    (x : Fin n → Bool) :
    ∀ (slots : List (FlatSlot n d)) (choices : List FlatChoice) (βAcc : OrdRestr n)
      (bAcc qAcc : List Bool),
      FlatChoicesValid slots choices →
      FlatMatchInput δs_prev (completeAssign (chainCum δs_prev) x) βAcc bAcc qAcc slots choices →
      let Q := flatAllBetaStars δs_prev βAcc bAcc qAcc slots choices
      (∃ βs, SerialSat δs_prev βAcc (flatToSubSteps bAcc qAcc slots choices) βs) ∧
      Q.length = (choices.map (·.t)).sum ∧
      (Q.map Prod.fst).Nodup ∧
      Disjoint (ordDom Q) (ordDom βAcc) ∧
      ordAgrees Q x
  | [], [], _, _, _, _, _ => by
      simp [flatToSubSteps, flatAllBetaStars, ordAgrees, ordDom]
      exact ⟨[], by simp [SerialSat]⟩
  | [], _ :: _, _, _, _, hcv, _ => by cases hcv
  | _ :: _, [], _, _, _, hcv, _ => by cases hcv
  | sl :: sRest, ch :: cRest, βAcc, bAcc, qAcc, ⟨hl_v, _, _, _, _, hcv⟩, hmat => by
      rcases hmat with ⟨hl, β, _, _, hfol, hβ_ag, hnd_β, hdom_β, ht_eq, _, _, _, _, hrest⟩
      have heval : flatStepEval δs_prev βAcc bAcc qAcc sl ch = some β := by
        simp only [flatStepEval, hl, ↓reduceDIte]; exact hfol
      have hdisj_β : Disjoint (ordDom β) (ordDom βAcc) := by
        rw [Finset.disjoint_left]; intro w hw1 hw2
        have hg := hdom_β hw1
        rw [RegFormula.supp_restrict, restrDom_ordToRestr, ordDom_ordOverwrite,
          Finset.mem_sdiff] at hg
        exact hg.2 hw2
      obtain ⟨⟨βs_r, hsat_r⟩, ih_len, ih_nd, ih_disj, ih_ag⟩ :=
        flatMatchInput_to_subSteps_and_stars δs_prev x sRest cRest
          (βAcc ++ β) (bAcc ++ ch.b) (qAcc ++ ch.q) hcv hrest
      let cur := ordFilter (stars (chainCum δs_prev)) β
      have hcur_nd : (cur.map Prod.fst).Nodup :=
        hnd_β.sublist (List.Sublist.map _ List.filter_sublist)
      have hcur_dom : ordDom cur ⊆ ordDom β := by
        intro w hw; simp only [cur, ordFilter, ordDom, List.mem_toFinset, List.mem_map,
          List.mem_filter] at hw ⊢
        obtain ⟨p, hp, rfl⟩ := hw; exact ⟨p, hp.1, rfl⟩
      have hdisj_tail_cur : Disjoint
          (ordDom (flatAllBetaStars δs_prev (βAcc ++ β) (bAcc ++ ch.b) (qAcc ++ ch.q) sRest cRest))
          (ordDom cur) :=
        Finset.disjoint_of_subset_right (Finset.Subset.trans hcur_dom
          (fun w hw => by simp [ordDom]; exact Or.inr (by simpa [ordDom] using hw))) ih_disj
      have hQ_eq : flatAllBetaStars δs_prev βAcc bAcc qAcc (sl :: sRest) (ch :: cRest) =
          cur ++ flatAllBetaStars δs_prev (βAcc ++ β) (bAcc ++ ch.b) (qAcc ++ ch.q) sRest cRest := by
        simp only [flatAllBetaStars, heval, cur]
      dsimp only; rw [hQ_eq]
      refine ⟨⟨β :: βs_r, ?_⟩, ?_, ?_, ?_, ?_⟩
      · simp only [flatToSubSteps, hl, ↓reduceDIte, SerialSat]
        exact ⟨hfol, hsat_r⟩
      · simp only [List.length_append, List.map_cons, List.sum_cons, ← ht_eq, ih_len, cur]
      · simp only [List.map_append, List.nodup_append]
        refine ⟨hcur_nd, ih_nd, fun w hw1 b hb heq => ?_⟩
        subst heq
        exact Finset.disjoint_left.mp hdisj_tail_cur
          (List.mem_toFinset.mpr hb) (List.mem_toFinset.mpr hw1)
      · rw [ordDom, List.map_append, List.toFinset_append, Finset.disjoint_union_left]
        refine ⟨Finset.disjoint_of_subset_left hcur_dom hdisj_β, ?_⟩
        exact Finset.disjoint_of_subset_right
          (fun w hw => by simp [ordDom]; exact Or.inl (by simpa [ordDom] using hw)) ih_disj
      · intro p hp
        rcases List.mem_append.mp hp with hp1 | hp2
        · have hp' : p ∈ β ∧ p.1 ∈ stars (chainCum δs_prev) := by simpa [cur, ordFilter] using hp1
          have hnone : chainCum δs_prev p.1 = none := (Finset.mem_filter.mp hp'.2).2
          have hag := hβ_ag p hp'.1
          simpa [completeAssign, hnone] using hag
        · exact ih_ag p hp2

/-- Individual `muFlat` bound from `SerialSwitchingHyp`:
`muFlat ps_prev slots choices ≤ (1 / (4 * e)) ^ (choices.map (·.t)).sum`. -/
theorem muFlat_le_pow {n d : ℕ} {ps_prev : Fin d → ℝ}
    (h0 : ∀ i, 0 ≤ ps_prev i) (h1 : ∀ i, ps_prev i ≤ 1)
    {Psub : RegFormula n d → Prop} (hih : SerialSwitchingHyp Psub ps_prev)
    (slots : List (FlatSlot n d)) (choices : List FlatChoice)
    (heff : FlatSlotsEffValid slots 0) (hcv : FlatChoicesValid slots choices)
    (hP : ∀ sl ∈ slots, ∀ c ∈ sl.cs, Psub c) :
    muFlat ps_prev slots choices ≤ (1 / (4 * Real.exp 1)) ^ (choices.map (·.t)).sum := by
  classical
  let T := (choices.map (·.t)).sum
  let subSteps := flatToSubSteps [] [] slots choices
  obtain ⟨hPsub, hvalSub, hsumSub⟩ :=
    flatToSubSteps_props slots choices [] [] 0 0 rfl rfl rfl heff hcv hP
  have hprob := hih subSteps hPsub hvalSub
  rw [hsumSub] at hprob
  have hinner : ∀ δs_prev : RestrChain n d,
      (2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool,
          (if FlatMatchInput δs_prev (completeAssign (chainCum δs_prev) x) [] [] [] slots choices
            then (1 : ℝ) else 0) ≤
        (2 : ℝ)⁻¹ ^ T * (if ∃ βs, SerialSat δs_prev [] subSteps βs then (1 : ℝ) else 0) := by
    intro δs_prev
    by_cases hsat : ∃ βs, SerialSat δs_prev [] subSteps βs
    · rw [ite_eq_left hsat, mul_one]
      let Q := flatAllBetaStars δs_prev [] [] [] slots choices
      by_cases hex : ∃ x : Fin n → Bool,
          FlatMatchInput δs_prev (completeAssign (chainCum δs_prev) x) [] [] [] slots choices
      · obtain ⟨x₀, hx₀⟩ := hex
        obtain ⟨_, hQlen, hQnd, _, _⟩ :=
          flatMatchInput_to_subSteps_and_stars δs_prev x₀ slots choices [] [] [] hcv hx₀
        have hTn : T ≤ n := by
          have h1 : (ordDom Q).card ≤ n := (Finset.card_le_univ _).trans (by simp)
          unfold ordDom at h1
          rw [List.toFinset_card_of_nodup hQnd, List.length_map, hQlen] at h1
          exact h1
        have hsub :
            Finset.univ.filter (fun x : Fin n → Bool =>
                FlatMatchInput δs_prev (completeAssign (chainCum δs_prev) x) [] [] [] slots choices) ⊆
              Finset.univ.filter (fun x : Fin n → Bool => ordAgrees Q x) := by
          intro x hx
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          exact (flatMatchInput_to_subSteps_and_stars δs_prev x slots choices [] [] [] hcv
            (Finset.mem_filter.mp hx).2).2.2.2.2
        have hcard :
            ((Finset.univ.filter (fun x : Fin n → Bool =>
                FlatMatchInput δs_prev (completeAssign (chainCum δs_prev) x) [] [] [] slots choices)).card : ℝ) ≤
              (2 : ℝ) ^ (n - T) := by
          have h1 : _ ≤ 2 ^ (n - T) := (Finset.card_le_card hsub).trans
            (le_of_eq (by rw [card_ordAgrees_nodup Q hQnd, hQlen]))
          exact_mod_cast h1
        rw [Finset.sum_boole]
        calc
          (2 : ℝ)⁻¹ ^ n * _ ≤ (2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ (n - T) :=
                mul_le_mul_of_nonneg_left hcard (by positivity)
          _ = (2 : ℝ)⁻¹ ^ T := by
                have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
                have h2T : (0 : ℝ) < (2 : ℝ) ^ T := by positivity
                have hsplit : (2 : ℝ) ^ n = (2 : ℝ) ^ T * (2 : ℝ) ^ (n - T) := by
                  rw [← pow_add, Nat.add_sub_cancel' hTn]
                rw [inv_pow, inv_pow, ← div_eq_inv_mul, div_eq_iff (ne_of_gt h2n), hsplit]
                field_simp [ne_of_gt h2T]
      · push Not at hex
        have h0' : ∑ x : Fin n → Bool,
            (if FlatMatchInput δs_prev (completeAssign (chainCum δs_prev) x) [] [] [] slots choices
              then (1 : ℝ) else 0) = 0 := by
          apply Finset.sum_eq_zero; intro x _; simp [hex x]
        rw [h0', mul_zero]; positivity
    · rw [ite_eq_right hsat, mul_zero]
      have h0' : ∑ x : Fin n → Bool,
          (if FlatMatchInput δs_prev (completeAssign (chainCum δs_prev) x) [] [] [] slots choices
            then (1 : ℝ) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro x _
        split_ifs with hx
        · exfalso; exact hsat
            (flatMatchInput_to_subSteps_and_stars δs_prev x slots choices [] [] [] hcv hx).1
        · rfl
      rw [h0', mul_zero]
  unfold muFlat chainExpect
  calc
    ∑ δs_prev : RestrChain n d, chainPMF ps_prev δs_prev *
        ((2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool,
          if FlatMatchInput δs_prev (completeAssign (chainCum δs_prev) x) [] [] [] slots choices
            then 1 else 0)
        ≤ ∑ δs_prev : RestrChain n d, chainPMF ps_prev δs_prev *
            ((2 : ℝ)⁻¹ ^ T * (if ∃ βs, SerialSat δs_prev [] subSteps βs then 1 else 0)) := by
          apply Finset.sum_le_sum; intro δs_prev _
          exact mul_le_mul_of_nonneg_left (hinner δs_prev) (chainPMF_nonneg h0 h1 δs_prev)
    _ = (2 : ℝ)⁻¹ ^ T * chainProb ps_prev (fun δs => ∃ βs, SerialSat δs [] subSteps βs) := by
          unfold chainProb
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro δs_prev _
          split_ifs <;> ring
    _ ≤ (2 : ℝ)⁻¹ ^ T * (1 / (2 * Real.exp 1)) ^ T :=
          mul_le_mul_of_nonneg_left hprob (by positivity)
    _ = (1 / (4 * Real.exp 1)) ^ T := by
          rw [← mul_pow]; congr 1; ring

/-- Exact finite set of fixed-length positive compositions `ts` (`ts.length = r`, `ts.sum = T`). -/
def fixedLenCompositions : ℕ → ℕ → Finset (List ℕ)
  | 0, 0 => {[]}
  | 0, _ + 1 => ∅
  | _ + 1, 0 => ∅
  | r + 1, T + 1 =>
      (Finset.Icc 1 (T + 1)).biUnion fun t =>
        (fixedLenCompositions r (T + 1 - t)).image (t :: ·)

/-- Membership in `fixedLenCompositions r T`. -/
theorem mem_fixedLenCompositions_of_spec :
    ∀ (r T : ℕ) (ts : List ℕ),
      ts.length = r → (∀ t ∈ ts, 1 ≤ t) → ts.sum = T → ts ∈ fixedLenCompositions r T
  | 0, 0, [], _, _, _ => by simp [fixedLenCompositions]
  | 0, _ + 1, [], _, _, hs => by simp at hs
  | 0, _, _ :: _, hl, _, _ => by simp at hl
  | _ + 1, _, [], hl, _, _ => by simp at hl
  | r + 1, 0, t :: ts, _, hp, hs => by
      have ht := hp t List.mem_cons_self
      simp only [List.sum_cons] at hs; omega
  | r + 1, T + 1, t :: ts, hl, hp, hs => by
      simp only [fixedLenCompositions, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image]
      have ht1 : 1 ≤ t := hp t List.mem_cons_self
      have htsum : t + ts.sum = T + 1 := by simpa [List.sum_cons] using hs
      refine ⟨t, ⟨ht1, by omega⟩, ts,
        mem_fixedLenCompositions_of_spec r (T + 1 - t) ts (by simpa using hl)
          (fun u hu => hp u (List.mem_cons_of_mem _ hu)) (by omega), rfl⟩

/-- Specification of every element in `fixedLenCompositions r T`. -/
theorem mem_fixedLenCompositions_spec :
    ∀ (r T : ℕ) (ts : List ℕ),
      ts ∈ fixedLenCompositions r T → ts.length = r ∧ (∀ t ∈ ts, 1 ≤ t) ∧ ts.sum = T
  | 0, 0, ts, h => by
      simp only [fixedLenCompositions, Finset.mem_singleton] at h; subst h; simp
  | 0, _ + 1, _, h => by simp [fixedLenCompositions] at h
  | _ + 1, 0, _, h => by simp [fixedLenCompositions] at h
  | r + 1, T + 1, ts, h => by
      simp only [fixedLenCompositions, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image] at h
      obtain ⟨t, ⟨ht1, ht2⟩, rest, hrest, rfl⟩ := h
      obtain ⟨hl, hp, hs⟩ := mem_fixedLenCompositions_spec r (T + 1 - t) rest hrest
      refine ⟨by simp [hl], ?_, ?_⟩
      · intro u hu; rcases List.mem_cons.mp hu with rfl | hu'
        · exact ht1
        · exact hp u hu'
      · simp only [List.sum_cons, hs]; omega

/-- Upper bound `(fixedLenCompositions r T).card ≤ Nat.choose (T - 1) (r - 1)` for `1 ≤ r ≤ T`. -/
theorem card_fixedLenCompositions_le :
    ∀ (T r : ℕ), 1 ≤ r → r ≤ T → (fixedLenCompositions r T).card ≤ Nat.choose (T - 1) (r - 1)
  | 0, _, hr, hrt => by omega
  | T' + 1, 0, hr, _ => by omega
  | T' + 1, 1, _, _ => by
      have hsub : fixedLenCompositions 1 (T' + 1) ⊆ {[T' + 1]} := by
        intro ts hts
        obtain ⟨hl, _, hs⟩ := mem_fixedLenCompositions_spec 1 (T' + 1) ts hts
        cases ts with
        | nil => simp at hl
        | cons t rest =>
            cases rest with
            | nil => simp at hs; simp [hs]
            | cons _ _ => simp at hl
      have hc := Finset.card_le_card hsub
      simpa using hc
  | T' + 1, r' + 2, _, hrt => by
      have hsub :
          fixedLenCompositions (r' + 2) (T' + 1) ⊆
            (fixedLenCompositions (r' + 1) T').image (1 :: ·) ∪
              (fixedLenCompositions (r' + 2) T').image (fun l =>
                match l with | [] => [] | u :: us => (u + 1) :: us) := by
        intro ts hts
        obtain ⟨hl, hp, hs⟩ := mem_fixedLenCompositions_spec (r' + 2) (T' + 1) ts hts
        cases ts with
        | nil => simp at hl
        | cons t rest =>
            have ht1 : 1 ≤ t := hp t List.mem_cons_self
            have hrp : ∀ u ∈ rest, 1 ≤ u := fun u hu => hp u (List.mem_cons_of_mem _ hu)
            have hrlen : rest.length = r' + 1 := by simpa using hl
            have hsum_t : t + rest.sum = T' + 1 := by simpa [List.sum_cons] using hs
            by_cases hteq : t = 1
            · subst hteq
              refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨rest, ?_, rfl⟩)
              exact mem_fixedLenCompositions_of_spec (r' + 1) T' rest hrlen hrp (by omega)
            · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(t - 1) :: rest, ?_, ?_⟩)
              · refine mem_fixedLenCompositions_of_spec (r' + 2) T' ((t - 1) :: rest)
                  (by simp [hrlen]) ?_ (by simp only [List.sum_cons]; omega)
                intro u hu; rcases List.mem_cons.mp hu with rfl | hu'
                · omega
                · exact hrp u hu'
              · simp only; congr 1; omega
      have hc1 : (fixedLenCompositions (r' + 1) T').card ≤ Nat.choose (T' - 1) r' := by
        by_cases hle : r' + 1 ≤ T'
        · exact card_fixedLenCompositions_le T' (r' + 1) (by omega) hle
        · have hemp : fixedLenCompositions (r' + 1) T' = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro ts hts
            obtain ⟨hl, hp, hs⟩ := mem_fixedLenCompositions_spec (r' + 1) T' ts hts
            have : (r' + 1) ≤ ts.sum := by
              have aux : ∀ l : List ℕ, (∀ x ∈ l, 1 ≤ x) → l.length ≤ l.sum := by
                intro l; induction l with
                | nil => intro _; simp
                | cons a as ih =>
                    intro ha
                    have := ha a List.mem_cons_self
                    have := ih (fun x hx => ha x (List.mem_cons_of_mem _ hx))
                    simp; omega
              rw [← hl]; exact aux ts hp
            omega
          simp [hemp]
      have hc2 : (fixedLenCompositions (r' + 2) T').card ≤ Nat.choose (T' - 1) (r' + 1) := by
        by_cases hle : r' + 2 ≤ T'
        · exact card_fixedLenCompositions_le T' (r' + 2) (by omega) hle
        · have hemp : fixedLenCompositions (r' + 2) T' = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro ts hts
            obtain ⟨hl, hp, hs⟩ := mem_fixedLenCompositions_spec (r' + 2) T' ts hts
            have : (r' + 2) ≤ ts.sum := by
              have aux : ∀ l : List ℕ, (∀ x ∈ l, 1 ≤ x) → l.length ≤ l.sum := by
                intro l; induction l with
                | nil => intro _; simp
                | cons a as ih =>
                    intro ha
                    have := ha a List.mem_cons_self
                    have := ih (fun x hx => ha x (List.mem_cons_of_mem _ hx))
                    simp; omega
              rw [← hl]; exact aux ts hp
            omega
          simp [hemp]
      have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hadd := hc.trans (Nat.add_le_add
        (Finset.card_image_le.trans hc1) (Finset.card_image_le.trans hc2))
      have hT1 : 1 ≤ T' := by omega
      have hch_eq : Nat.choose (T' - 1) r' + Nat.choose (T' - 1) (r' + 1) =
          Nat.choose T' (r' + 1) := by
        have hch := Nat.choose_succ_succ (T' - 1) r'
        rw [Nat.succ_eq_add_one, Nat.sub_add_cancel hT1, Nat.succ_eq_add_one] at hch
        exact hch.symm
      simpa [hch_eq] using hadd

/-- Unpacked head triple `(idx, t, b)` prior to choosing selector `q ∈ boolListsCard t sSub`. -/
structure FlatHead where
  idx : ℕ
  t : ℕ
  b : List Bool
  deriving DecidableEq, Repr

/-- Helper: sum over a `biUnion` is at most the double sum when summands are nonnegative. -/
private theorem sum_biUnion_le_of_nonneg' {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hunion : ∑ x ∈ t a ∪ s'.biUnion t, f x ≤
          ∑ x ∈ t a, f x + ∑ x ∈ s'.biUnion t, f x := by
        have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s'.biUnion t) (f := f)
        have hinter : 0 ≤ ∑ x ∈ t a ∩ s'.biUnion t, f x := Finset.sum_nonneg (fun x _ => hf x)
        linarith
      linarith

/-- Helper: sum over an image `s.image g` is at most `∑ a ∈ s, f (g a)` when `0 ≤ f`. -/
private theorem sum_image_le_of_nonneg' {α β : Type*} [DecidableEq β]
    (s : Finset α) (g : α → β) (f : β → ℝ) (hf : ∀ y, 0 ≤ f y) :
    ∑ y ∈ s.image g, f y ≤ ∑ a ∈ s, f (g a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
      rw [Finset.image_insert, Finset.sum_insert ha]
      by_cases hm : g a ∈ s'.image g
      · rw [Finset.insert_eq_of_mem hm]
        linarith [hf (g a)]
      · rw [Finset.sum_insert hm]
        linarith

/-- Finite set of valid heads `(idx, t, b)` (`max 1 sl.sSub ≤ t ≤ n`) for one `FlatSlot n d`. -/
def slotHeads {d : ℕ} (n : ℕ) (sl : FlatSlot n d) : Finset FlatHead :=
  (Finset.range sl.cs.length).biUnion fun idx =>
    (Finset.Icc (max 1 sl.sSub) n).biUnion fun t =>
      (boolLists t).image fun b => ⟨idx, t, b⟩

/-- Finite set of valid choices `(idx, t, b, q)` for one `FlatSlot n d`. -/
def slotChoices {d : ℕ} (n : ℕ) (sl : FlatSlot n d) : Finset FlatChoice :=
  (slotHeads n sl).biUnion fun h =>
    (boolListsCard h.t sl.sSub).image fun q => ⟨h.idx, h.t, h.b, q⟩

/-- Finite set of all valid head lists across `slots`. -/
def allHeadsList {d : ℕ} (n : ℕ) : List (FlatSlot n d) → Finset (List FlatHead)
  | [] => {[]}
  | sl :: sr =>
      (slotHeads n sl).biUnion fun h =>
        (allHeadsList n sr).image (h :: ·)

/-- Finite set of all valid choice lists across `slots`. -/
def allSlotChoices {d : ℕ} (n : ℕ) : List (FlatSlot n d) → Finset (List FlatChoice)
  | [] => {[]}
  | sl :: sr =>
      (slotChoices n sl).biUnion fun ch =>
        (allSlotChoices n sr).image (ch :: ·)

/-- Causal strategy `q^*` extending each head prefix `pref ++ [h]` with a selector `q`. -/
def applyQStrat (qS : List FlatHead → List Bool) :
    List FlatHead → List FlatHead → List FlatChoice
  | _, [] => []
  | pref, h :: hr =>
      ⟨h.idx, h.t, h.b, qS (pref ++ [h])⟩ :: applyQStrat qS (pref ++ [h]) hr

/-- Validity predicate stating `qS` selects elements of `boolListsCard h.t sl.sSub`. -/
def ValidQStratOn {d : ℕ} (n : ℕ) (qS : List FlatHead → List Bool) :
    List (FlatSlot n d) → List FlatHead → List FlatHead → Prop
  | [], _, _ => True
  | _ :: _, _, [] => True
  | sl :: sr, pref, h :: hr =>
      qS (pref ++ [h]) ∈ boolListsCard h.t sl.sSub ∧ ValidQStratOn n qS sr (pref ++ [h]) hr

/-- Every `choices` satisfying `FlatMatchRestr` lies in `allSlotChoices n slots` and satisfies
`FlatChoicesValid slots choices`. -/
private theorem flatMatchRestr_mem_allSlotChoices {n d : ℕ} (δs : RestrChain n (d + 1)) :
    ∀ (slots : List (FlatSlot n d)) (choices : List FlatChoice) (βAcc : OrdRestr n)
      (bAcc qAcc : List Bool),
      FlatMatchRestr δs βAcc bAcc qAcc slots choices →
      choices ∈ allSlotChoices n slots ∧ FlatChoicesValid slots choices
  | [], [], _, _, _, _ => by simp [allSlotChoices, FlatChoicesValid]
  | [], _ :: _, _, _, _, h => by cases h
  | _ :: _, [], _, _, _, h => by cases h
  | sl :: sRest, ch :: cRest, βAcc, bAcc, qAcc, hflat => by
      rcases hflat with ⟨hl, β, _, _, _, _, _, _, _, _, ht1, htn, hb_mem, _, hq_mem, hrest⟩
      obtain ⟨ihm, ihv⟩ := flatMatchRestr_mem_allSlotChoices δs sRest cRest
        (βAcc ++ β) (bAcc ++ ch.b) (qAcc ++ ch.q) hrest
      have hq_pair := mem_boolListsCard.mp hq_mem
      have hsle : sl.sSub ≤ ch.t := by
        rw [← hq_pair.2, ← hq_pair.1]
        exact List.count_le_length
      have hhead : ⟨ch.idx, ch.t, ch.b⟩ ∈ slotHeads n sl := by
        simp only [slotHeads, Finset.mem_biUnion, Finset.mem_range, Finset.mem_Icc,
          Finset.mem_image]
        exact ⟨ch.idx, hl, ch.t, ⟨max_le ht1 hsle, htn⟩, ch.b, hb_mem, rfl⟩
      have hch : ch ∈ slotChoices n sl := by
        simp only [slotChoices, Finset.mem_biUnion, Finset.mem_image]
        exact ⟨⟨ch.idx, ch.t, ch.b⟩, hhead, ch.q, hq_mem, rfl⟩
      refine ⟨?_, ⟨hl, ht1, htn, hb_mem, hq_mem, ihv⟩⟩
      simp only [allSlotChoices, Finset.mem_biUnion, Finset.mem_image]
      exact ⟨ch, hch, cRest, ihm, rfl⟩

/-- Applying a valid `qS` on `hs ∈ allHeadsList n slots` yields `FlatChoicesValid`. -/
private theorem applyQStrat_valid {n d : ℕ} (qS : List FlatHead → List Bool) :
    ∀ (slots : List (FlatSlot n d)) (pref hs : List FlatHead),
      hs ∈ allHeadsList n slots →
      ValidQStratOn n qS slots pref hs →
      FlatChoicesValid slots (applyQStrat qS pref hs)
  | [], _, hs, hhs, _ => by
      simp only [allHeadsList, Finset.mem_singleton] at hhs; subst hhs
      simp [applyQStrat, FlatChoicesValid]
  | sl :: sr, pref, hs, hhs, hv => by
      simp only [allHeadsList, Finset.mem_biUnion, Finset.mem_image] at hhs
      obtain ⟨h, hh, hrest, hhrest, rfl⟩ := hhs
      simp only [slotHeads, Finset.mem_biUnion, Finset.mem_range, Finset.mem_Icc,
        Finset.mem_image] at hh
      obtain ⟨idx, hidx, t, ⟨ht_max, htn⟩, b, hb, rfl⟩ := hh
      have ht1 : 1 ≤ t := (le_max_left _ _).trans ht_max
      obtain ⟨hq, hv_r⟩ := hv
      refine ⟨hidx, ht1, htn, hb, hq, applyQStrat_valid qS sr _ hrest hhrest hv_r⟩

/-- Helper: congruence for `applyQStrat` when two strategies agree on nonempty suffixes of `pref`. -/
private theorem applyQStrat_congr (q₁ q₂ : List FlatHead → List Bool) :
    ∀ (pref hs : List FlatHead),
      (∀ l : List FlatHead, l ≠ [] → q₁ (pref ++ l) = q₂ (pref ++ l)) →
      applyQStrat q₁ pref hs = applyQStrat q₂ pref hs
  | _, [], _ => rfl
  | pref, h :: hr, heq => by
      simp only [applyQStrat]
      congr 1
      · congr 1; exact heq [h] (by simp)
      · exact applyQStrat_congr q₁ q₂ (pref ++ [h]) hr
          (fun l hl => by simpa [List.append_assoc] using heq ([h] ++ l) (by simp))

/-- Helper: congruence for `ValidQStratOn` when two strategies agree on nonempty suffixes of `pref`. -/
private theorem validQStratOn_congr {d : ℕ} (n : ℕ) (q₁ q₂ : List FlatHead → List Bool) :
    ∀ (slots : List (FlatSlot n d)) (pref hs : List FlatHead),
      (∀ l : List FlatHead, l ≠ [] → q₁ (pref ++ l) = q₂ (pref ++ l)) →
      ValidQStratOn n q₁ slots pref hs → ValidQStratOn n q₂ slots pref hs
  | [], _, _, _, h => h
  | _ :: _, _, [], _, h => h
  | _ :: sr, pref, h :: hr, heq, ⟨h1, h2⟩ => by
      refine ⟨?_, ?_⟩
      · rw [← heq [h] (by simp)]; exact h1
      · exact validQStratOn_congr n q₁ q₂ sr (pref ++ [h]) hr
          (fun l hl => by simpa [List.append_assoc] using heq ([h] ++ l) (by simp)) h2

/-- **Top-Down Causal Strategy Extraction (`Proposition 27` Step 2):**
Pulls all `q ∈ boolListsCard h.t sl.sSub` choices out into a single causal prefix strategy `qS`. -/
theorem exists_optimal_serial_strategy {n d : ℕ} :
    ∀ (slots : List (FlatSlot n d)) (pref : List FlatHead)
      (W : List FlatChoice → ℝ), (∀ c, 0 ≤ W c) →
      ∃ qS : List FlatHead → List Bool,
        (∀ hs ∈ allHeadsList n slots, ValidQStratOn n qS slots pref hs) ∧
        ∑ choices ∈ allSlotChoices n slots, W choices ≤
          ∑ hs ∈ allHeadsList n slots,
            ((List.zipWith (fun sl h => Nat.choose h.t sl.sSub) slots hs).prod : ℝ) *
              W (applyQStrat qS pref hs)
  | [], _, W, _ => by
      refine ⟨fun _ => [], fun _ _ => trivial, ?_⟩
      simp [allSlotChoices, allHeadsList, applyQStrat]
  | sl :: sr, pref, W, hW => by
      classical
      let f : FlatHead → List Bool → ℝ := fun h q =>
        ∑ cRest ∈ allSlotChoices n sr, W (⟨h.idx, h.t, h.b, q⟩ :: cRest)
      have hf_nn : ∀ h q, 0 ≤ f h q := fun h q =>
        Finset.sum_nonneg (fun _ _ => hW _)
      let q1Opt : FlatHead → List Bool := fun h =>
        if hne : (boolListsCard h.t sl.sSub).Nonempty then
          (Finset.exists_max_image (boolListsCard h.t sl.sSub) (f h) hne).choose
        else []
      have hq1_spec : ∀ h : FlatHead,
          (boolListsCard h.t sl.sSub).Nonempty →
            q1Opt h ∈ boolListsCard h.t sl.sSub ∧
            ∀ q ∈ boolListsCard h.t sl.sSub, f h q ≤ f h (q1Opt h) := by
        intro h hne
        have hc := (Finset.exists_max_image (boolListsCard h.t sl.sSub) (f h) hne).choose_spec
        simpa [q1Opt, hne] using hc
      have hne_head : ∀ h ∈ slotHeads n sl, (boolListsCard h.t sl.sSub).Nonempty := by
        intro h hh
        simp only [slotHeads, Finset.mem_biUnion, Finset.mem_range, Finset.mem_Icc,
          Finset.mem_image] at hh
        obtain ⟨_, _, t, ⟨ht_max, _⟩, _, _, rfl⟩ := hh
        have hle : sl.sSub ≤ t := (le_max_right _ _).trans ht_max
        rw [← Finset.card_pos, card_boolListsCard]
        exact Nat.choose_pos hle
      have hstep1 :
          ∑ choices ∈ allSlotChoices n (sl :: sr), W choices ≤
            ∑ h ∈ slotHeads n sl,
              ((Nat.choose h.t sl.sSub : ℝ) * f h (q1Opt h)) := by
        have hbi :
            ∑ choices ∈ allSlotChoices n (sl :: sr), W choices ≤
              ∑ ch ∈ slotChoices n sl, ∑ cRest ∈ allSlotChoices n sr, W (ch :: cRest) := by
          conv_lhs => unfold allSlotChoices
          refine (sum_biUnion_le_of_nonneg' _ _ _ hW).trans ?_
          apply Finset.sum_le_sum; intro ch _
          exact sum_image_le_of_nonneg' (allSlotChoices n sr) (ch :: ·) W (fun _ => hW _)
        refine hbi.trans ?_
        have hbi2 :
            ∑ ch ∈ slotChoices n sl, ∑ cRest ∈ allSlotChoices n sr, W (ch :: cRest) ≤
              ∑ h ∈ slotHeads n sl, ∑ q ∈ boolListsCard h.t sl.sSub, f h q := by
          conv_lhs => unfold slotChoices
          refine (sum_biUnion_le_of_nonneg' (slotHeads n sl) _ _ (fun _ =>
            Finset.sum_nonneg (fun _ _ => hW _))).trans ?_
          apply Finset.sum_le_sum; intro h _
          exact sum_image_le_of_nonneg' (boolListsCard h.t sl.sSub)
            (fun q => ⟨h.idx, h.t, h.b, q⟩) (fun ch => ∑ cRest ∈ allSlotChoices n sr, W (ch :: cRest))
            (fun _ => Finset.sum_nonneg (fun _ _ => hW _))
        refine hbi2.trans ?_
        apply Finset.sum_le_sum; intro h hh
        obtain ⟨_, hmax⟩ := hq1_spec h (hne_head h hh)
        calc
          ∑ q ∈ boolListsCard h.t sl.sSub, f h q
              ≤ ∑ _q ∈ boolListsCard h.t sl.sSub, f h (q1Opt h) := Finset.sum_le_sum hmax
          _ = ((boolListsCard h.t sl.sSub).card : ℝ) * f h (q1Opt h) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ = (Nat.choose h.t sl.sSub : ℝ) * f h (q1Opt h) := by rw [card_boolListsCard]
      have hih : ∀ h : FlatHead,
          ∃ qSh : List FlatHead → List Bool,
            (∀ hs ∈ allHeadsList n sr, ValidQStratOn n qSh sr (pref ++ [h]) hs) ∧
            ∑ cRest ∈ allSlotChoices n sr, W (⟨h.idx, h.t, h.b, q1Opt h⟩ :: cRest) ≤
              ∑ hs ∈ allHeadsList n sr,
                ((List.zipWith (fun s h' => Nat.choose h'.t s.sSub) sr hs).prod : ℝ) *
                  W (⟨h.idx, h.t, h.b, q1Opt h⟩ :: applyQStrat qSh (pref ++ [h]) hs) :=
        fun h => exists_optimal_serial_strategy sr (pref ++ [h])
          (fun cRest => W (⟨h.idx, h.t, h.b, q1Opt h⟩ :: cRest)) (fun _ => hW _)
      choose qTail hqTail_val hqTail_le using hih
      let qS : List FlatHead → List Bool := fun args =>
        if hlen : args.length = pref.length + 1 then
          q1Opt (args[pref.length]'(by omega))
        else if hgt : pref.length + 1 < args.length then
          qTail (args[pref.length]'(by omega)) args
        else []
      have hqS_head : ∀ h : FlatHead, qS (pref ++ [h]) = q1Opt h := by
        intro h
        have hl : (pref ++ [h]).length = pref.length + 1 := by simp
        simp only [qS, hl, ↓reduceDIte, List.getElem_append_right (le_refl _), Nat.sub_self,
          List.getElem_cons_zero]
      have hqS_tail : ∀ (h : FlatHead) (l : List FlatHead), l ≠ [] →
          qS ((pref ++ [h]) ++ l) = qTail h ((pref ++ [h]) ++ l) := by
        intro h l hl_ne
        have hpos_l : 1 ≤ l.length := List.length_pos_of_ne_nil hl_ne
        have hlen1 : ((pref ++ [h]) ++ l).length ≠ pref.length + 1 := by simp; omega
        have hlen2 : pref.length + 1 < ((pref ++ [h]) ++ l).length := by simp; omega
        simp only [qS, hlen1, ↓reduceDIte, hlen2]
        refine congrArg (fun x => qTail x ((pref ++ [h]) ++ l)) ?_
        simp [List.append_assoc]
      refine ⟨qS, ?_, ?_⟩
      · intro hs hhs
        simp only [allHeadsList, Finset.mem_biUnion, Finset.mem_image] at hhs
        obtain ⟨h, hh, hr, hhr, rfl⟩ := hhs
        refine ⟨?_, ?_⟩
        · rw [hqS_head]; exact (hq1_spec h (hne_head h hh)).1
        · exact validQStratOn_congr n (qTail h) qS sr (pref ++ [h]) hr
            (fun l hl => (hqS_tail h l hl).symm) (hqTail_val h hr hhr)
      · have hsplit_all :
            ∑ hs ∈ allHeadsList n (sl :: sr),
                ((List.zipWith (fun s h' => Nat.choose h'.t s.sSub) (sl :: sr) hs).prod : ℝ) *
                  W (applyQStrat qS pref hs) =
              ∑ h ∈ slotHeads n sl, ∑ hr ∈ allHeadsList n sr,
                ((Nat.choose h.t sl.sSub : ℝ) *
                  ((List.zipWith (fun s h' => Nat.choose h'.t s.sSub) sr hr).prod : ℝ)) *
                  W (⟨h.idx, h.t, h.b, q1Opt h⟩ :: applyQStrat (qTail h) (pref ++ [h]) hr) := by
          conv_lhs => unfold allHeadsList
          rw [Finset.sum_biUnion]
          · apply Finset.sum_congr rfl; intro h _
            rw [Finset.sum_image (fun x _ y _ hxy => (List.cons.inj hxy).2)]
            apply Finset.sum_congr rfl; intro hr _
            have happ := applyQStrat_congr qS (qTail h) (pref ++ [h]) hr (hqS_tail h)
            simp only [List.zipWith_cons_cons, List.prod_cons, Nat.cast_mul, applyQStrat,
              hqS_head, happ]
          · intro h₁ _ h₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]; intro xs h1 h2
            obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨_, _, hc⟩ := Finset.mem_image.mp h2
            exact hne (List.cons.inj hc).1.symm
        rw [hsplit_all]
        refine hstep1.trans ?_
        apply Finset.sum_le_sum; intro h _
        calc
          (Nat.choose h.t sl.sSub : ℝ) * f h (q1Opt h)
              ≤ (Nat.choose h.t sl.sSub : ℝ) *
                  ∑ hr ∈ allHeadsList n sr,
                    ((List.zipWith (fun s h' => Nat.choose h'.t s.sSub) sr hr).prod : ℝ) *
                      W (⟨h.idx, h.t, h.b, q1Opt h⟩ :: applyQStrat (qTail h) (pref ++ [h]) hr) :=
                mul_le_mul_of_nonneg_left (hqTail_le h) (Nat.cast_nonneg _)
          _ = ∑ hr ∈ allHeadsList n sr,
                ((Nat.choose h.t sl.sSub : ℝ) *
                  ((List.zipWith (fun s h' => Nat.choose h'.t s.sSub) sr hr).prod : ℝ)) *
                  W (⟨h.idx, h.t, h.b, q1Opt h⟩ :: applyQStrat (qTail h) (pref ++ [h]) hr) := by
                rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro hr _; ring

/-- Helper: product of `C(h.t, sl.sSub)` is at most `C(∑ h.t, ∑ sl.sSub)`. -/
private theorem prod_choose_zipWith_le {n d : ℕ} :
    ∀ (slots : List (FlatSlot n d)) (hs : List FlatHead),
      slots.length = hs.length →
      (List.zipWith (fun sl h => Nat.choose h.t sl.sSub) slots hs).prod ≤
        Nat.choose (hs.map (·.t)).sum (slots.map (·.sSub)).sum
  | [], [], _ => by simp
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | sl :: sr, h :: hr, hlen => by
      simp only [List.zipWith_cons_cons, List.prod_cons, List.map_cons, List.sum_cons]
      have ih := prod_choose_zipWith_le sr hr (by simpa using hlen)
      exact (Nat.mul_le_mul_left _ ih).trans
        (choose_mul_choose_le h.t (hr.map (·.t)).sum sl.sSub (sr.map (·.sSub)).sum)

/-- Helper: causal strategy uniqueness — for fixed `(δs_prev, x, slots)` and causal strategy `qS`,
at most one head list `hs ∈ allHeadsList n slots` satisfies `FlatMatchInput` under `qS`. -/
private theorem flatMatchInput_uniq_on_assign {n d : ℕ} (δs_prev : RestrChain n d)
    (x : Fin n → Bool) (qS : List FlatHead → List Bool) :
    ∀ (slots : List (FlatSlot n d)) (pref : List FlatHead) (βAcc : OrdRestr n)
      (bAcc qAcc : List Bool) (hs₁ hs₂ : List FlatHead),
      hs₁.length = slots.length → hs₂.length = slots.length →
      FlatMatchInput δs_prev x βAcc bAcc qAcc slots (applyQStrat qS pref hs₁) →
      FlatMatchInput δs_prev x βAcc bAcc qAcc slots (applyQStrat qS pref hs₂) →
      hs₁ = hs₂
  | [], _, _, _, _, [], [], _, _, _, _ => rfl
  | [], _, _, _, _, _ :: _, _, h1, _, _, _ => by simp at h1
  | [], _, _, _, _, _, _ :: _, _, h2, _, _ => by simp at h2
  | _ :: _, _, _, _, _, [], _, h1, _, _, _ => by simp at h1
  | _ :: _, _, _, _, _, _, [], _, h2, _, _ => by simp at h2
  | sl :: sRest, pref, βAcc, bAcc, qAcc, h₁ :: r₁, h₂ :: r₂, hlen1, hlen2, hm1, hm2 => by
      simp only [applyQStrat] at hm1 hm2
      rcases hm1 with ⟨hl1, β₁, hbef1, heval1, hfol1, hβ1_ag, _, _, ht1, _, _, _, _, hm1_r⟩
      rcases hm2 with ⟨hl2, β₂, hbef2, heval2, hfol2, hβ2_ag, _, _, ht2, _, _, _, _, hm2_r⟩
      have hidx : h₁.idx = h₂.idx := by
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · have hcontra := hbef2 ⟨h₁.idx, hl1⟩ hlt
          rw [heval1] at hcontra; simp at hcontra
        · have hcontra := hbef1 ⟨h₂.idx, hl2⟩ hgt
          rw [heval2] at hcontra; simp at hcontra
      let γ := ordOverwrite (stars (chainCum δs_prev)) βAcc (mergeBits bAcc qAcc sl.effPrefix)
      let G := (sl.cs[h₁.idx]'hl1).restrict (ordToRestr γ)
      have hvalG := (rossman19_lemma20_canonTree_valid δs_prev G).2
      have hfol2' : (canonTree δs_prev G).follow h₂.b = some β₂ := by
        simpa [G, γ, hidx] using hfol2
      obtain ⟨hb_eq, hβ_eq⟩ :=
        CanonTree.Valid.follow_uniq_on_assign x hvalG hfol1 hβ1_ag hfol2' hβ2_ag
      subst hβ_eq
      have ht_eq : h₁.t = h₂.t := (ht1 : h₁.t = _).trans ht2.symm
      have hhead_eq : h₁ = h₂ := by
        cases h₁; cases h₂; simp only [FlatHead.mk.injEq]
        exact ⟨hidx, ht_eq, hb_eq⟩
      subst hhead_eq
      congr 1
      exact flatMatchInput_uniq_on_assign δs_prev x qS sRest (pref ++ [h₁])
        (βAcc ++ β₁) (bAcc ++ h₁.b) (qAcc ++ qS (pref ++ [h₁])) r₁ r₂
        (by simpa using hlen1) (by simpa using hlen2) hm1_r hm2_r

/-- Total probability `∑ hs ∈ allHeadsList n slots, muFlat ps_prev slots (applyQStrat qS [] hs) ≤ 1`
for any causal strategy `qS`. -/
theorem sum_muFlat_strategy_le_one {n d : ℕ} {ps_prev : Fin d → ℝ}
    (h0 : ∀ i, 0 ≤ ps_prev i) (h1 : ∀ i, ps_prev i ≤ 1)
    (slots : List (FlatSlot n d)) (qS : List FlatHead → List Bool) :
    ∑ hs ∈ allHeadsList n slots, muFlat ps_prev slots (applyQStrat qS [] hs) ≤ 1 := by
  classical
  have hlen : ∀ hs ∈ allHeadsList n slots, hs.length = slots.length := by
    intro hs hhs
    induction slots generalizing hs with
    | nil => simp only [allHeadsList, Finset.mem_singleton] at hhs; subst hhs; rfl
    | cons _ sr ih =>
        simp only [allHeadsList, Finset.mem_biUnion, Finset.mem_image] at hhs
        obtain ⟨_, _, hr, hhr, rfl⟩ := hhs
        simp [ih hr hhr]
  unfold muFlat chainExpect
  rw [Finset.sum_comm]
  calc
    ∑ δs_prev : RestrChain n d, ∑ hs ∈ allHeadsList n slots,
        chainPMF ps_prev δs_prev * ((2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool,
          if FlatMatchInput δs_prev (completeAssign (chainCum δs_prev) x) [] [] [] slots
              (applyQStrat qS [] hs)
            then 1 else 0)
        = ∑ δs_prev : RestrChain n d, chainPMF ps_prev δs_prev *
            ((2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool, ∑ hs ∈ allHeadsList n slots,
              if FlatMatchInput δs_prev (completeAssign (chainCum δs_prev) x) [] [] [] slots
                  (applyQStrat qS [] hs)
                then 1 else 0) := by
          apply Finset.sum_congr rfl; intro δs_prev _
          rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    _ ≤ ∑ δs_prev : RestrChain n d, chainPMF ps_prev δs_prev := by
          apply Finset.sum_le_sum; intro δs_prev _
          refine mul_le_of_le_one_right (chainPMF_nonneg h0 h1 δs_prev) ?_
          have hinner : ∀ x : Fin n → Bool,
              ∑ hs ∈ allHeadsList n slots,
                (if FlatMatchInput δs_prev (completeAssign (chainCum δs_prev) x) [] [] [] slots
                    (applyQStrat qS [] hs)
                  then (1 : ℝ) else 0) ≤ 1 := by
            intro x
            by_cases hex : ∃ hs ∈ allHeadsList n slots,
                FlatMatchInput δs_prev (completeAssign (chainCum δs_prev) x) [] [] [] slots
                  (applyQStrat qS [] hs)
            · obtain ⟨hs₀, hhs₀, hx₀⟩ := hex
              rw [Finset.sum_eq_single hs₀]
              · simp [hx₀]
              · intro hs hhs hne
                by_cases hxm : FlatMatchInput δs_prev (completeAssign (chainCum δs_prev) x)
                    [] [] [] slots (applyQStrat qS [] hs)
                · exfalso
                  exact hne (flatMatchInput_uniq_on_assign δs_prev
                    (completeAssign (chainCum δs_prev) x) qS slots [] [] [] [] hs hs₀
                    (hlen hs hhs) (hlen hs₀ hhs₀) hxm hx₀)
                · simp [hxm]
              · intro hnot; exact absurd hhs₀ hnot
            · push Not at hex
              have h0' : ∑ hs ∈ allHeadsList n slots,
                  (if FlatMatchInput δs_prev (completeAssign (chainCum δs_prev) x) [] [] [] slots
                      (applyQStrat qS [] hs)
                    then (1 : ℝ) else 0) = 0 := by
                apply Finset.sum_eq_zero; intro hs hhs; simp [hex hs hhs]
              rw [h0']; norm_num
          calc
            (2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool, ∑ hs ∈ allHeadsList n slots,
                (if FlatMatchInput δs_prev (completeAssign (chainCum δs_prev) x) [] [] [] slots
                    (applyQStrat qS [] hs)
                  then (1 : ℝ) else 0)
                ≤ (2 : ℝ)⁻¹ ^ n * ∑ _x : Fin n → Bool, (1 : ℝ) :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _ => hinner x))
                    (by positivity)
            _ = (2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ n := by
                  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun,
                    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one]; push_cast; rfl
            _ = 1 := by rw [← mul_pow]; norm_num
    _ = 1 := chainPMF_sum_eq_one ps_prev

/-- Helper: `Finset` of valid gate-child index lists across `slots`. -/
private def slotIdxsFinset {n d : ℕ} : List (FlatSlot n d) → Finset (List ℕ)
  | [] => {[]}
  | sl :: sr => (Finset.range sl.cs.length).biUnion fun idx =>
      (slotIdxsFinset sr).image (idx :: ·)

/-- Helper: cardinality bound `(slotIdxsFinset slots).card ≤ m ^ slots.length`. -/
private theorem card_slotIdxsFinset_le {n d m : ℕ} :
    ∀ slots : List (FlatSlot n d), (∀ sl ∈ slots, sl.cs.length ≤ m) →
      (slotIdxsFinset slots).card ≤ m ^ slots.length
  | [], _ => by simp [slotIdxsFinset]
  | sl :: sr, hm => by
      simp only [slotIdxsFinset, List.length_cons, pow_succ']
      refine Finset.card_biUnion_le.trans ?_
      have ih := card_slotIdxsFinset_le sr (fun s hs => hm s (List.mem_cons_of_mem _ hs))
      have h1 :
          ∑ _i ∈ Finset.range sl.cs.length, ((slotIdxsFinset sr).image (_i :: ·)).card ≤
            ∑ _i ∈ Finset.range sl.cs.length, m ^ sr.length :=
        Finset.sum_le_sum (fun _ _ => Finset.card_image_le.trans ih)
      refine h1.trans ?_
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (hm sl List.mem_cons_self)

/-- Helper: `Finset` of `hs` lists matching exact `idxs` and `ts`. -/
private def headsOfSpec {n d : ℕ} :
    List (FlatSlot n d) → List ℕ → List ℕ → Finset (List FlatHead)
  | [], [], [] => {[]}
  | _ :: sr, idx :: ir, t :: tr =>
      (boolLists t).biUnion fun b =>
        (headsOfSpec sr ir tr).image (⟨idx, t, b⟩ :: ·)
  | _, _, _ => ∅

/-- Helper: `(headsOfSpec slots idxs ts).card ≤ 2 ^ ts.sum`. -/
private theorem card_headsOfSpec_le {n d : ℕ} :
    ∀ (slots : List (FlatSlot n d)) (idxs ts : List ℕ),
      (headsOfSpec slots idxs ts).card ≤ 2 ^ ts.sum
  | [], [], [] => by simp [headsOfSpec]
  | [], _ :: _, _ => by simp [headsOfSpec]
  | [], [], _ :: _ => by simp [headsOfSpec]
  | _ :: _, [], _ => by simp [headsOfSpec]
  | _ :: _, _ :: _, [] => by simp [headsOfSpec]
  | _ :: sr, idx :: ir, t :: tr => by
      simp only [headsOfSpec, List.sum_cons, pow_add]
      refine Finset.card_biUnion_le.trans ?_
      have ih := card_headsOfSpec_le sr ir tr
      have h1 :
          ∑ _b ∈ boolLists t, ((headsOfSpec sr ir tr).image (⟨idx, t, _b⟩ :: ·)).card ≤
            ∑ _b ∈ boolLists t, 2 ^ tr.sum :=
        Finset.sum_le_sum (fun _ _ => Finset.card_image_le.trans ih)
      refine h1.trans ?_
      rw [Finset.sum_const, card_boolLists, smul_eq_mul]

/-- Helper: every `hs ∈ allHeadsList n slots` decomposes into `(idxs, T, ts)`. -/
private theorem mem_allHeadsList_props {n d : ℕ} :
    ∀ (slots : List (FlatSlot n d)) (hs : List FlatHead),
      hs ∈ allHeadsList n slots →
      hs.length = slots.length ∧
      hs.map (·.idx) ∈ slotIdxsFinset slots ∧
      slots.length ≤ (hs.map (·.t)).sum ∧
      (hs.map (·.t)).sum ≤ slots.length * n ∧
      hs.map (·.t) ∈ fixedLenCompositions slots.length (hs.map (·.t)).sum ∧
      hs ∈ headsOfSpec slots (hs.map (·.idx)) (hs.map (·.t))
  | [], hs, hhs => by
      simp only [allHeadsList, Finset.mem_singleton] at hhs; subst hhs
      simp [slotIdxsFinset, fixedLenCompositions, headsOfSpec]
  | sl :: sr, hs, hhs => by
      simp only [allHeadsList, Finset.mem_biUnion, Finset.mem_image] at hhs
      obtain ⟨h, hh, hr, hhr, rfl⟩ := hhs
      simp only [slotHeads, Finset.mem_biUnion, Finset.mem_range, Finset.mem_Icc,
        Finset.mem_image] at hh
      obtain ⟨idx, hidx, t, ⟨ht_max, htn⟩, b, hb, rfl⟩ := hh
      have ht1 : 1 ≤ t := (le_max_left _ _).trans ht_max
      obtain ⟨ih_len, ih_idx, ih_lo, ih_hi, ih_comp, ih_spec⟩ := mem_allHeadsList_props sr hr hhr
      have hpos_all : ∀ u ∈ (t :: hr.map (·.t)), 1 ≤ u := by
        intro u hu; rcases List.mem_cons.mp hu with rfl | hu'
        · exact ht1
        · exact (mem_fixedLenCompositions_spec sr.length (hr.map (·.t)).sum _ ih_comp).2.1 u hu'
      refine ⟨by simp [ih_len], ?_, ?_, ?_, ?_, ?_⟩
      · simp only [List.map_cons, slotIdxsFinset, Finset.mem_biUnion, Finset.mem_range,
          Finset.mem_image]
        exact ⟨idx, hidx, hr.map (·.idx), ih_idx, rfl⟩
      · simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
      · simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.succ_mul]; omega
      · exact mem_fixedLenCompositions_of_spec (sl :: sr).length (t + (hr.map (·.t)).sum)
          (t :: hr.map (·.t)) (by simp [ih_len]) hpos_all rfl
      · simp only [List.map_cons, headsOfSpec, Finset.mem_biUnion, Finset.mem_image]
        exact ⟨b, hb, hr, ih_spec, rfl⟩

/-- Helper: every `hs ∈ headsOfSpec slots idxs ts` has `(hs.map (·.t)).sum = ts.sum`. -/
private theorem sum_t_of_mem_headsOfSpec {n d : ℕ} :
    ∀ (slots : List (FlatSlot n d)) (idxs ts : List ℕ) (hs : List FlatHead),
      hs ∈ headsOfSpec slots idxs ts → (hs.map (·.t)).sum = ts.sum
  | [], [], [], hs, h => by
      simp only [headsOfSpec, Finset.mem_singleton] at h; subst h; simp
  | [], _ :: _, _, _, h => by simp [headsOfSpec] at h
  | [], [], _ :: _, _, h => by simp [headsOfSpec] at h
  | _ :: _, [], _, _, h => by simp [headsOfSpec] at h
  | _ :: _, _ :: _, [], _, h => by simp [headsOfSpec] at h
  | _ :: sr, _ :: ir, _ :: tr, hs, h => by
      simp only [headsOfSpec, Finset.mem_biUnion, Finset.mem_image] at h
      obtain ⟨_, _, hr, hhr, rfl⟩ := h
      simp only [List.map_cons, List.sum_cons, sum_t_of_mem_headsOfSpec sr ir tr hr hhr]

/-- Helper: every `FlatSlot` generated by `buildFlatSlots steps part` draws children from `steps`. -/
private theorem buildFlatSlots_child_prop {n d : ℕ} {Psub : RegFormula n d → Prop} :
    ∀ (steps : List (SerialStep n (d + 1))) (part : List (List ℕ)),
      (∀ st ∈ steps, ∀ c ∈ st.formula.2, Psub c) →
      ∀ sl ∈ buildFlatSlots steps part, ∀ c ∈ sl.cs, Psub c
  | [], _, _, _, hsl, _, _ => by cases hsl
  | _ :: _, [], _, _, hsl, _, _ => by cases hsl
  | st :: sr, sL :: pR, hP, sl, hsl, c, hc => by
      simp only [buildFlatSlots, List.mem_append] at hsl
      rcases hsl with h1 | h2
      · have hcs : ∀ (s : List ℕ) (rb ep : List Bool),
            sl ∈ splitStageSlots st.formula.1 st.formula.2 s rb ep → sl.cs = st.formula.2 := by
          intro s; induction s with
          | nil => intro _ _ hx; simp [splitStageSlots] at hx
          | cons _ sr' ihs =>
              intro rb ep hx
              simp only [splitStageSlots, List.mem_cons] at hx
              rcases hx with rfl | hx'
              · rfl
              · exact ihs _ _ hx'
        rw [hcs sL st.branchBits st.prefixBits h1] at hc
        exact hP st List.mem_cons_self c hc
      · exact buildFlatSlots_child_prop sr pR (fun u hu => hP u (List.mem_cons_of_mem _ hu))
          sl h2 c hc

/-- **Proposition 27 (Rossman 2019, Serial Depth-`d` Switching Lemma):**
For every `k ≥ 1`, `m ≥ 1`, and depth-`(d + 1)` serial stages `steps` whose gate children lie in
`Psub` and have top fan-in `≤ m`, if `SerialSwitchingHyp Psub (Fin.init ps)` holds, then for
`s = ∑ st.branchBits.length` and `p = ps (Fin.last d)`,
`chainProb ps (fun δs => ∃ αs, SerialSat δs [] steps αs) ≤ (4 * Real.exp 1 * p * (Real.log m + 1)) ^ s`. -/
theorem rossman19_prop27_serial_switching {n d m : ℕ} (hm : 1 ≤ m)
    {Psub : RegFormula n d → Prop} {ps : Fin (d + 1) → ℝ}
    (h0 : ∀ i, 0 ≤ ps i) (h1 : ∀ i, ps i ≤ 1)
    (hih : SerialSwitchingHyp Psub (Fin.init ps))
    (steps : List (SerialStep n (d + 1))) (hval : SerialStepsValid (d + 1) steps 0)
    (hfan : ∀ st ∈ steps, st.formula.2.length ≤ m)
    (hP : ∀ st ∈ steps, ∀ c ∈ st.formula.2, Psub c) :
    chainProb ps (fun δs => ∃ αs, SerialSat δs [] steps αs) ≤
      (4 * Real.exp 1 * ps (Fin.last d) * (Real.log (m : ℝ) + 1)) ^
        (steps.map (·.branchBits.length)).sum := by
  classical
  let s := (steps.map (·.branchBits.length)).sum
  let p := ps (Fin.last d)
  by_cases hsteps : steps = []
  · subst hsteps
    simp only [List.map_nil, List.sum_nil, pow_zero]
    unfold chainProb
    calc
      (∑ δs : RestrChain n (d + 1),
          if ∃ αs, SerialSat δs [] [] αs then chainPMF ps δs else 0)
          ≤ ∑ δs : RestrChain n (d + 1), chainPMF ps δs :=
            Finset.sum_le_sum (fun δs _ => by
              split_ifs
              · exact le_refl _
              · exact chainPMF_nonneg h0 h1 δs)
      _ = 1 := chainPMF_sum_eq_one ps
  · have hs_pos_nat : 1 ≤ s := by
      cases steps with
      | nil => exact absurd rfl hsteps
      | cons st _ =>
          have hb := hval.1
          simp only [s, List.map_cons, List.sum_cons]; omega
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos_nat
    have hpart_unpack :
        ∀ δs : RestrChain n (d + 1), (∃ αs, SerialSat δs [] steps αs) →
          ∃ part ∈ allStagePartitions steps, ∃ choices ∈ allSlotChoices n (buildFlatSlots steps part),
            FlatMatchRestr δs [] [] [] (buildFlatSlots steps part) choices := by
      intro δs ⟨αs, hsat⟩
      obtain ⟨part, hpart, choices, hflat⟩ :=
        rossman19_lemma26_serial_unpack δs steps αs hval hsat
      exact ⟨part, hpart, choices, (flatMatchRestr_mem_allSlotChoices δs _ _ [] [] [] hflat).1, hflat⟩
    have hmono1 :
        chainProb ps (fun δs => ∃ αs, SerialSat δs [] steps αs) ≤
          chainProb ps (fun δs => ∃ part ∈ allStagePartitions steps,
            ∃ choices ∈ allSlotChoices n (buildFlatSlots steps part),
              FlatMatchRestr δs [] [] [] (buildFlatSlots steps part) choices) :=
      chainProb_mono h0 h1 hpart_unpack
    have hunion1 :
        chainProb ps (fun δs => ∃ part ∈ allStagePartitions steps,
            ∃ choices ∈ allSlotChoices n (buildFlatSlots steps part),
              FlatMatchRestr δs [] [] [] (buildFlatSlots steps part) choices) ≤
          ∑ part ∈ allStagePartitions steps,
            ∑ choices ∈ allSlotChoices n (buildFlatSlots steps part),
              chainProb ps (fun δs => FlatMatchRestr δs [] [] [] (buildFlatSlots steps part) choices) := by
      refine (chainProb_exists_le_sum h0 h1 (allStagePartitions steps) _).trans ?_
      apply Finset.sum_le_sum; intro part _
      exact chainProb_exists_le_sum h0 h1 (allSlotChoices n (buildFlatSlots steps part)) _
    have h0_prev : ∀ i, 0 ≤ Fin.init ps i := fun i => h0 i.castSucc
    have h1_prev : ∀ i, Fin.init ps i ≤ 1 := fun i => h1 i.castSucc
    have hp_nn : 0 ≤ p := h0 (Fin.last d)
    have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
    have hper_part :
        ∀ part ∈ allStagePartitions steps,
          ∑ choices ∈ allSlotChoices n (buildFlatSlots steps part),
            chainProb ps (fun δs => FlatMatchRestr δs [] [] [] (buildFlatSlots steps part) choices) ≤
            (2 * Real.exp 1 * p * (Real.log (m : ℝ) + 1)) ^ s := by
      intro part hpart
      let slots := buildFlatSlots steps part
      obtain ⟨hsl_ne, hsl_sum, hsl_props⟩ := buildFlatSlots_props steps part 0 hpart hval hfan
      have hr_pos : 1 ≤ slots.length := hsl_ne hsteps
      have hr_le_s : slots.length ≤ s := by
        have hlen_sum : ∀ l : List (FlatSlot n d), (∀ sl ∈ l, 1 ≤ sl.sSub) →
            l.length ≤ (l.map (·.sSub)).sum := by
          intro l; induction l with
          | nil => intro _; simp
          | cons u ur ih =>
              intro h
              have := h u List.mem_cons_self
              have := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
              simp; omega
        exact (hlen_sum slots (fun sl hsl => (hsl_props sl hsl).1)).trans_eq hsl_sum
      have heff_slots : FlatSlotsEffValid slots 0 := buildFlatSlots_effValid steps part 0 hpart hval
      have hP_slots : ∀ sl ∈ slots, ∀ c ∈ sl.cs, Psub c :=
        buildFlatSlots_child_prop steps part hP
      have hfan_slots : ∀ sl ∈ slots, sl.cs.length ≤ m :=
        fun sl hsl => (hsl_props sl hsl).2.2
      have hcoup :
          ∑ choices ∈ allSlotChoices n slots,
              chainProb ps (fun δs => FlatMatchRestr δs [] [] [] slots choices) ≤
            (2 * p) ^ s * ∑ choices ∈ allSlotChoices n slots, muFlat (Fin.init ps) slots choices := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum; intro choices _
        have hcb := chainProb_flatMatchRestr_le ps h0 h1 slots choices
        simpa [slots, hsl_sum, s, p] using hcb
      obtain ⟨qS, hqS_val, hqS_le⟩ :=
        exists_optimal_serial_strategy slots [] (muFlat (Fin.init ps) slots)
          (muFlat_nonneg h0_prev h1_prev slots)
      let μ : List FlatHead → ℝ := fun hs => muFlat (Fin.init ps) slots (applyQStrat qS [] hs)
      let t : List FlatHead → ℝ := fun hs => (((hs.map (·.t)).sum : ℕ) : ℝ)
      have hμ_nn : ∀ hs ∈ allHeadsList n slots, 0 ≤ μ hs :=
        fun _ _ => muFlat_nonneg h0_prev h1_prev slots _
      have ht_nn : ∀ hs ∈ allHeadsList n slots, 0 ≤ t hs :=
        fun _ _ => by dsimp only [t]; exact Nat.cast_nonneg _
      have hμ_sum : ∑ hs ∈ allHeadsList n slots, μ hs ≤ 1 :=
        sum_muFlat_strategy_le_one h0_prev h1_prev slots qS
      let M : ℝ := (m : ℝ) ^ s
      have hM1 : 1 ≤ M := one_le_pow₀ (by exact_mod_cast hm)
      have hexp_sum : ∑ hs ∈ allHeadsList n slots, Real.exp (t hs) * μ hs ≤ M := by
        have hterm : ∀ hs ∈ allHeadsList n slots,
            Real.exp (t hs) * μ hs ≤ (1 / 4 : ℝ) ^ (hs.map (·.t)).sum := by
          intro hs hhs
          have hcv := applyQStrat_valid qS slots [] hs hhs (hqS_val hs hhs)
          have happly_ts : ((applyQStrat qS [] hs).map (·.t)).sum = (hs.map (·.t)).sum := by
            clear hhs hcv
            have aux : ∀ (pr hlist : List FlatHead),
                ((applyQStrat qS pr hlist).map (·.t)).sum = (hlist.map (·.t)).sum := by
              intro pr hlist; induction hlist generalizing pr with
              | nil => simp [applyQStrat]
              | cons u ur ih => simp [applyQStrat, ih]
            exact aux [] hs
          have hmu := muFlat_le_pow h0_prev h1_prev hih slots (applyQStrat qS [] hs)
            heff_slots hcv hP_slots
          rw [happly_ts] at hmu
          have hexp_nat : Real.exp (((hs.map (·.t)).sum : ℕ) : ℝ) =
              (Real.exp 1) ^ (hs.map (·.t)).sum := by
            rw [← Real.exp_nat_mul, mul_one]
          dsimp only [μ, t]
          rw [hexp_nat]
          calc
            (Real.exp 1) ^ (hs.map (·.t)).sum * muFlat (Fin.init ps) slots (applyQStrat qS [] hs)
                ≤ (Real.exp 1) ^ (hs.map (·.t)).sum *
                    (1 / (4 * Real.exp 1)) ^ (hs.map (·.t)).sum :=
                  mul_le_mul_of_nonneg_left hmu (by positivity)
            _ = (1 / 4 : ℝ) ^ (hs.map (·.t)).sum := by
                  rw [← mul_pow]; congr 1
                  field_simp [ne_of_gt (Real.exp_pos 1)]
        have hsub_heads :
            allHeadsList n slots ⊆
              (slotIdxsFinset slots).biUnion fun idxs =>
                (Finset.Icc slots.length (slots.length * n)).biUnion fun T =>
                  (fixedLenCompositions slots.length T).biUnion fun ts =>
                    headsOfSpec slots idxs ts := by
          intro hs hhs
          obtain ⟨_, hidx, hlo, hhi, hcomp, hspec⟩ := mem_allHeadsList_props slots hs hhs
          simp only [Finset.mem_biUnion, Finset.mem_Icc]
          exact ⟨hs.map (·.idx), hidx, (hs.map (·.t)).sum, ⟨hlo, hhi⟩,
            hs.map (·.t), hcomp, hspec⟩
        have hquad :
            ∑ hs ∈ allHeadsList n slots, (1 / 4 : ℝ) ^ (hs.map (·.t)).sum ≤
              ∑ _idxs ∈ slotIdxsFinset slots, ∑ T ∈ Finset.Icc slots.length (slots.length * n),
                ∑ _ts ∈ fixedLenCompositions slots.length T, (1 / 2 : ℝ) ^ T := by
          refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_heads
            (fun _ _ _ => by positivity)).trans ?_
          refine (sum_biUnion_le_of_nonneg' _ _ _ (fun _ => by positivity)).trans ?_
          apply Finset.sum_le_sum; intro idxs _
          refine (sum_biUnion_le_of_nonneg' _ _ _ (fun _ => by positivity)).trans ?_
          apply Finset.sum_le_sum; intro T _
          refine (sum_biUnion_le_of_nonneg' _ _ _ (fun _ => by positivity)).trans ?_
          apply Finset.sum_le_sum; intro ts hts
          have hT_eq := (mem_fixedLenCompositions_spec slots.length T ts hts).2.2
          have hhead_le :
              ∑ hs ∈ headsOfSpec slots idxs ts, (1 / 4 : ℝ) ^ (hs.map (·.t)).sum ≤
                ((headsOfSpec slots idxs ts).card : ℝ) * (1 / 4 : ℝ) ^ T := by
            have heq :
                ∑ hs ∈ headsOfSpec slots idxs ts, (1 / 4 : ℝ) ^ (hs.map (·.t)).sum =
                  ((headsOfSpec slots idxs ts).card : ℝ) * (1 / 4 : ℝ) ^ T := by
              calc
                ∑ hs ∈ headsOfSpec slots idxs ts, (1 / 4 : ℝ) ^ (hs.map (·.t)).sum
                    = ∑ _hs ∈ headsOfSpec slots idxs ts, (1 / 4 : ℝ) ^ T := by
                      apply Finset.sum_congr rfl; intro hs hhs
                      rw [sum_t_of_mem_headsOfSpec slots idxs ts hs hhs, hT_eq]
                _ = ((headsOfSpec slots idxs ts).card : ℝ) * (1 / 4 : ℝ) ^ T := by
                      rw [Finset.sum_const, nsmul_eq_mul]
            exact heq.le
          refine hhead_le.trans ?_
          have h2le : ((headsOfSpec slots idxs ts).card : ℝ) ≤ (2 : ℝ) ^ T := by
            rw [← hT_eq]; exact_mod_cast card_headsOfSpec_le slots idxs ts
          calc
            ((headsOfSpec slots idxs ts).card : ℝ) * (1 / 4 : ℝ) ^ T
                ≤ (2 : ℝ) ^ T * (1 / 4 : ℝ) ^ T :=
                  mul_le_mul_of_nonneg_right h2le (by positivity)
            _ = (1 / 2 : ℝ) ^ T := by rw [← mul_pow]; norm_num
        have hlem9 := lemma9_neg_binom_partial_le hr_pos (slots.length * n)
          (ε := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
        have hsum_T :
            ∑ T ∈ Finset.Icc slots.length (slots.length * n),
                ∑ _ts ∈ fixedLenCompositions slots.length T, (1 / 2 : ℝ) ^ T ≤ 1 := by
          calc
            ∑ T ∈ Finset.Icc slots.length (slots.length * n),
                ∑ _ts ∈ fixedLenCompositions slots.length T, (1 / 2 : ℝ) ^ T
                = ∑ T ∈ Finset.Icc slots.length (slots.length * n),
                    (1 / 2 : ℝ) ^ T * ((fixedLenCompositions slots.length T).card : ℝ) := by
                  apply Finset.sum_congr rfl; intro T _
                  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
            _ ≤ ∑ T ∈ Finset.Icc slots.length (slots.length * n),
                    (1 - (1 / 2 : ℝ)) ^ T * (Nat.choose (T - 1) (slots.length - 1) : ℝ) := by
                  apply Finset.sum_le_sum; intro T hT
                  have hTr := (Finset.mem_Icc.mp hT).1
                  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
                  rw [h12]
                  apply mul_le_mul_of_nonneg_left _ (by positivity)
                  exact_mod_cast card_fixedLenCompositions_le T slots.length hr_pos hTr
            _ ≤ ((1 - (1 / 2 : ℝ)) / (1 / 2 : ℝ)) ^ slots.length := hlem9
            _ = 1 := by norm_num
        calc
          ∑ hs ∈ allHeadsList n slots, Real.exp (t hs) * μ hs
              ≤ ∑ hs ∈ allHeadsList n slots, (1 / 4 : ℝ) ^ (hs.map (·.t)).sum :=
                Finset.sum_le_sum hterm
          _ ≤ ∑ _idxs ∈ slotIdxsFinset slots, ∑ T ∈ Finset.Icc slots.length (slots.length * n),
                ∑ _ts ∈ fixedLenCompositions slots.length T, (1 / 2 : ℝ) ^ T := hquad
          _ ≤ ∑ _idxs ∈ slotIdxsFinset slots, (1 : ℝ) :=
                Finset.sum_le_sum (fun _ _ => hsum_T)
          _ = ((slotIdxsFinset slots).card : ℝ) := by simp
          _ ≤ (m : ℝ) ^ slots.length := by exact_mod_cast card_slotIdxsFinset_le slots hfan_slots
          _ ≤ (m : ℝ) ^ s := pow_le_pow_right₀ (by exact_mod_cast hm) hr_le_s
      have hlem12 := lemma12_convexity_subdist (allHeadsList n slots) hμ_nn hμ_sum ht_nn
        (by exact_mod_cast hs_pos_nat : (1 : ℝ) ≤ (s : ℝ)) hM1 hexp_sum
      have hlogM : (1 / (s : ℝ)) * Real.log M + 1 = Real.log (m : ℝ) + 1 := by
        dsimp only [M]
        rw [Real.log_pow]
        field_simp [ne_of_gt hs_pos]
      rw [hlogM] at hlem12
      have hchoose_bound :
          ∑ hs ∈ allHeadsList n slots,
              ((List.zipWith (fun sl h => Nat.choose h.t sl.sSub) slots hs).prod : ℝ) *
                μ hs ≤
            (Real.exp 1) ^ s * ∑ hs ∈ allHeadsList n slots, (t hs / (s : ℝ)) ^ (s : ℝ) * μ hs := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum; intro hs hhs
        have hlen := (mem_allHeadsList_props slots hs hhs).1
        have hpc :
            ((List.zipWith (fun sl h => Nat.choose h.t sl.sSub) slots hs).prod : ℝ) ≤
              (Nat.choose (hs.map (·.t)).sum s : ℝ) := by
          have := prod_choose_zipWith_le slots hs hlen.symm
          rw [hsl_sum] at this
          exact_mod_cast this
        have hch := choose_le_exp_div_pow (hs.map (·.t)).sum hs_pos_nat
        have hrew :
            (Real.exp 1 * (((hs.map (·.t)).sum : ℕ) : ℝ) / (s : ℝ)) ^ s =
              (Real.exp 1) ^ s * (t hs / (s : ℝ)) ^ (s : ℝ) := by
          dsimp only [t]
          rw [Real.rpow_natCast, ← mul_pow]
          congr 1; ring
        calc
          ((List.zipWith (fun sl h => Nat.choose h.t sl.sSub) slots hs).prod : ℝ) * μ hs
              ≤ (Real.exp 1 * (((hs.map (·.t)).sum : ℕ) : ℝ) / (s : ℝ)) ^ s * μ hs :=
                mul_le_mul_of_nonneg_right (hpc.trans hch) (hμ_nn hs hhs)
          _ = (Real.exp 1) ^ s * ((t hs / (s : ℝ)) ^ (s : ℝ) * μ hs) := by
                rw [hrew]; ring
      have hsum_mu_le :
          ∑ choices ∈ allSlotChoices n slots, muFlat (Fin.init ps) slots choices ≤
            (Real.exp 1) ^ s * (Real.log (m : ℝ) + 1) ^ s := by
        calc
          ∑ choices ∈ allSlotChoices n slots, muFlat (Fin.init ps) slots choices
              ≤ ∑ hs ∈ allHeadsList n slots,
                  ((List.zipWith (fun sl h => Nat.choose h.t sl.sSub) slots hs).prod : ℝ) * μ hs :=
                hqS_le
          _ ≤ (Real.exp 1) ^ s * ∑ hs ∈ allHeadsList n slots, (t hs / (s : ℝ)) ^ (s : ℝ) * μ hs :=
                hchoose_bound
          _ ≤ (Real.exp 1) ^ s * (Real.log (m : ℝ) + 1) ^ (s : ℝ) :=
                mul_le_mul_of_nonneg_left hlem12 (by positivity)
          _ = (Real.exp 1) ^ s * (Real.log (m : ℝ) + 1) ^ s := by rw [Real.rpow_natCast]
      calc
        ∑ choices ∈ allSlotChoices n slots,
            chainProb ps (fun δs => FlatMatchRestr δs [] [] [] slots choices)
            ≤ (2 * p) ^ s * ∑ choices ∈ allSlotChoices n slots, muFlat (Fin.init ps) slots choices :=
              hcoup
        _ ≤ (2 * p) ^ s * ((Real.exp 1) ^ s * (Real.log (m : ℝ) + 1) ^ s) :=
              mul_le_mul_of_nonneg_left hsum_mu_le (by positivity)
        _ = (2 * Real.exp 1 * p * (Real.log (m : ℝ) + 1)) ^ s := by
              rw [← mul_pow, ← mul_pow]; congr 1; ring
    calc
      chainProb ps (fun δs => ∃ αs, SerialSat δs [] steps αs)
          ≤ ∑ part ∈ allStagePartitions steps,
              ∑ choices ∈ allSlotChoices n (buildFlatSlots steps part),
                chainProb ps (fun δs => FlatMatchRestr δs [] [] [] (buildFlatSlots steps part) choices) :=
            hmono1.trans hunion1
      _ ≤ ∑ _part ∈ allStagePartitions steps, (2 * Real.exp 1 * p * (Real.log (m : ℝ) + 1)) ^ s :=
            Finset.sum_le_sum hper_part
      _ = ((allStagePartitions steps).card : ℝ) *
            (2 * Real.exp 1 * p * (Real.log (m : ℝ) + 1)) ^ s := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ s * (2 * Real.exp 1 * p * (Real.log (m : ℝ) + 1)) ^ s := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact_mod_cast card_allStagePartitions_le steps
      _ = (4 * Real.exp 1 * p * (Real.log (m : ℝ) + 1)) ^ s := by
            rw [← mul_pow]; congr 1; ring

/-- **Proposition 25 (Rossman 2019, Single-Formula Depth-`d` Switching Lemma):**
Specializing `rossman19_prop27_serial_switching` to `k = 1` gives
`Pr[(canonTree δs F).follow a ≠ none] ≤ (4 e p (ln m + 1)) ^ a.length` for nonempty `a`. -/
theorem rossman19_prop25_depth_d_switching {n d m : ℕ} (hm : 1 ≤ m)
    {Psub : RegFormula n d → Prop} {ps : Fin (d + 1) → ℝ}
    (h0 : ∀ i, 0 ≤ ps i) (h1 : ∀ i, ps i ≤ 1)
    (hih : SerialSwitchingHyp Psub (Fin.init ps))
    (F : RegFormula n (d + 1)) (hfan : F.2.length ≤ m) (hP : ∀ c ∈ F.2, Psub c)
    (a : List Bool) (ha : 1 ≤ a.length) :
    chainProb ps (fun δs => ∃ α, (canonTree δs F).follow a = some α) ≤
      (4 * Real.exp 1 * ps (Fin.last d) * (Real.log (m : ℝ) + 1)) ^ a.length := by
  have hmono :
      chainProb ps (fun δs => ∃ α, (canonTree δs F).follow a = some α) ≤
        chainProb ps (fun δs => ∃ αs, SerialSat δs [] [⟨F, a, []⟩] αs) := by
    refine chainProb_mono h0 h1 (fun δs ⟨α, hα⟩ => ⟨[α], ?_, trivial⟩)
    have hord0 : ordToRestr ([] : OrdRestr n) = emptyRestr := rfl
    rw [ordOverwrite, hord0, RegFormula.restrict_emptyRestr]
    exact hα
  have h27 := rossman19_prop27_serial_switching hm h0 h1 hih [⟨F, a, []⟩]
    ⟨ha, rfl, trivial⟩
    (fun st hst => by simp only [List.mem_singleton] at hst; subst hst; exact hfan)
    (fun st hst => by simp only [List.mem_singleton] at hst; subst hst; exact hP)
  simpa using hmono.trans h27

/-! ## Section 2: Repaired Lemma 28, Theorem 3, `AC⁰` Circuits, and Section 9 Refutation -/

/-- Inductive active/inactive state predicate for deterministic Lemma 28 coordinate conditioning:
`active = some (γWork, αAcc, Fcur, bsCur)` tracks both the current working restriction `γWork`
on `Fcur` (initialized with `ordOverwrite (stars δ₀) prefBase st.prefixBits`) and the partial
branch pairs `αAcc` appended onto `prefBase` for subsequent serial steps. -/
private def Depth1StateSat {n : ℕ} (δ : Restriction n) (prefBase : OrdRestr n)
    (active : Option (OrdRestr n × OrdRestr n × RegFormula n 1 × List Bool))
    (sRest : List (SerialStep n 1)) : Prop :=
  match active with
  | none => ∃ αs, SerialSat (constChain1 δ) prefBase sRest αs
  | some (γWork, αAcc, Fcur, bsCur) =>
      ∃ αTail αs,
        (canonTree (constChain1 δ) (Fcur.restrict (ordToRestr γWork))).follow bsCur = some αTail ∧
          SerialSat (constChain1 δ) (prefBase ++ αAcc ++ αTail) sRest αs

/-- Helper: remaining bit-budget in the `Depth1StateSat` loop. -/
private def depth1RemBits {n : ℕ}
    (active : Option (OrdRestr n × OrdRestr n × RegFormula n 1 × List Bool))
    (sRest : List (SerialStep n 1)) : ℕ :=
  (match active with | none => 0 | some (_, _, _, bs) => bs.length) +
    (sRest.map (·.branchBits.length)).sum

/-- Helper: termination measure for `depth1_partial_bound`. -/
private def depth1Measure {n : ℕ} (U : Finset (Fin n))
    (active : Option (OrdRestr n × OrdRestr n × RegFormula n 1 × List Bool))
    (sRest : List (SerialStep n 1)) : ℕ :=
  2 * (n - U.card) + 2 * sRest.length + (if active.isSome then 1 else 0)

/-- Helper: `ordOverwrite (stars δ) pref bits` agrees with `ordOverwrite (stars δ₀) pref bits`
whenever `ordDom pref ⊆ U` and `δ` agrees with `δ₀` on `U`. -/
private theorem ordOverwrite_stars_congr_on_dom {n : ℕ} {δ₀ δ : Restriction n} {U : Finset (Fin n)}
    (hδ : ∀ v ∈ U, δ v = δ₀ v) :
    ∀ (pref : OrdRestr n) (bits : List Bool), ordDom pref ⊆ U →
      ordOverwrite (stars δ) pref bits = ordOverwrite (stars δ₀) pref bits
  | [], _, _ => rfl
  | (v, a) :: rest, bits, hdom => by
      have hvU : v ∈ U := hdom (by simp [ordDom])
      have hdom_r : ordDom rest ⊆ U := fun w hw => hdom (by simp [ordDom] at hw ⊢; exact Or.inr hw)
      have hv_eq : (v ∈ stars δ) ↔ (v ∈ stars δ₀) := by simp [stars, hδ v hvU]
      simp only [ordOverwrite, hv_eq]
      split_ifs with hv
      · cases bits with
        | nil => simp [ordOverwrite_stars_congr_on_dom hδ rest [] hdom_r]
        | cons _ cs => simp [ordOverwrite_stars_congr_on_dom hδ rest cs hdom_r]
      · simp [ordOverwrite_stars_congr_on_dom hδ rest bits hdom_r]

/-- Strong-induction bound on `partialRestrictProb` for depth-1 serial `CanonTree` satisfaction,
requiring NO disjointness between variable sets of distinct steps. -/
private theorem depth1_partial_bound {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (m : ℕ) (U : Finset (Fin n)) (δ₀ : Restriction n) (prefBase : OrdRestr n)
    (active : Option (OrdRestr n × OrdRestr n × RegFormula n 1 × List Bool))
    (sRest : List (SerialStep n 1))
    (hm_le : depth1Measure U active sRest ≤ m)
    (hdom_base : ordDom prefBase ⊆ U)
    (hnone_inv : active = none → ∀ u ∈ U, δ₀ u = none → u ∈ ordDom prefBase)
    (hactive_inv : ∀ γWork αAcc Fcur bsCur, active = some (γWork, αAcc, Fcur, bsCur) →
      ordDom γWork ⊆ U ∧ ordDom αAcc ⊆ U ∧
      (∀ u ∈ U, δ₀ u = none → u ∈ ordDom γWork) ∧
      (∀ u ∈ U, δ₀ u = none → u ∈ ordDom (prefBase ++ αAcc))) :
    partialRestrictProb p U δ₀ (fun δ => Depth1StateSat δ prefBase active sRest) ≤
      (2 * p) ^ depth1RemBits active sRest := by
  cases active with
  | none =>
      have hU_base := hnone_inv rfl
      cases sRest with
      | nil =>
          simp only [depth1RemBits, List.map_nil, List.sum_nil, add_zero, pow_zero]
          exact partialRestrictProb_le_one hp0 hp1 U δ₀ _
      | cons st rest =>
          let γWork := ordOverwrite (stars δ₀) prefBase st.prefixBits
          have hdom_γ : ordDom γWork ⊆ U := by
            dsimp only [γWork]; rw [ordDom_ordOverwrite]; exact hdom_base
          have hU_γ : ∀ u ∈ U, δ₀ u = none → u ∈ ordDom γWork := by
            intro u hu hn; dsimp only [γWork]; rw [ordDom_ordOverwrite]; exact hU_base u hu hn
          have heq_sat : ∀ δ : Restriction n, (∀ v ∈ U, δ v = δ₀ v) →
              Depth1StateSat δ prefBase none (st :: rest) →
              Depth1StateSat δ prefBase (some (γWork, [], st.formula, st.branchBits)) rest := by
            intro δ hδ ⟨αsAll, h⟩
            cases αsAll with
            | nil => cases h
            | cons α₀ αs =>
                obtain ⟨hfol, hsat_r⟩ := h
                have hov : ordOverwrite (stars (chainCum (constChain1 δ))) prefBase st.prefixBits =
                    γWork := by
                  rw [chainCum_constChain1]
                  exact ordOverwrite_stars_congr_on_dom hδ prefBase st.prefixBits hdom_base
                rw [hov] at hfol
                exact ⟨α₀, αs, hfol, by simpa using hsat_r⟩
          have hbits_eq : depth1RemBits none (st :: rest) =
              depth1RemBits (some (γWork, [], st.formula, st.branchBits)) rest := by
            simp [depth1RemBits]
          rw [hbits_eq]
          refine (partialRestrictProb_mono hp0 hp1 U δ₀ heq_sat).trans ?_
          cases m with
          | zero =>
              simp only [depth1Measure, List.length_cons, Option.isSome_none, Bool.false_eq_true,
                ↓reduceIte, add_zero] at hm_le
              omega
          | succ m' =>
              refine depth1_partial_bound hp0 hp1 m' U δ₀ prefBase
                (some (γWork, [], st.formula, st.branchBits)) rest ?_ hdom_base
                (fun h => by cases h) ?_
              · simp only [depth1Measure, List.length_cons, Option.isSome_none, Option.isSome_some,
                  Bool.false_eq_true, ↓reduceIte] at hm_le ⊢
                omega
              · intro _ _ _ _ heq
                rcases Option.some.inj heq with ⟨rfl, rfl, rfl, rfl⟩
                refine ⟨hdom_γ, by simp [ordDom], hU_γ, fun u hu hn => by
                  simpa using hU_base u hu hn⟩
  | some cfg =>
      rcases cfg with ⟨γWork, αAcc, ⟨isOr, cs⟩, bsCur⟩
      obtain ⟨hdom_γ, hdom_acc, hU_γ, hU_pa⟩ :=
        hactive_inv γWork αAcc (isOr, cs) bsCur rfl
      let Fγ := (RegFormula.gate isOr cs).restrict (ordToRestr γWork)
      let δ_U : Restriction n := fun v => if v ∈ U then δ₀ v else none
      have hfrom_leaf :
          (∀ δ : Restriction n, (∀ v ∈ U, δ v = δ₀ v) → canonTree (constChain1 δ) Fγ = .leaf) →
          partialRestrictProb p U δ₀
              (fun δ => Depth1StateSat δ prefBase (some (γWork, αAcc, (isOr, cs), bsCur)) sRest) ≤
            (2 * p) ^ depth1RemBits (some (γWork, αAcc, (isOr, cs), bsCur)) sRest := by
        intro hleaf
        cases bsCur with
        | nil =>
            have hsat_step : ∀ δ : Restriction n, (∀ v ∈ U, δ v = δ₀ v) →
                Depth1StateSat δ prefBase (some (γWork, αAcc, (isOr, cs), [])) sRest →
                Depth1StateSat δ (prefBase ++ αAcc) none sRest := by
              intro δ hδ ⟨α₀, αs, hfol, hrest⟩
              rw [hleaf δ hδ, CanonTree.follow, Option.some.injEq] at hfol
              subst hfol
              exact ⟨αs, by simpa [List.append_nil] using hrest⟩
            have hbits_eq : depth1RemBits (some (γWork, αAcc, (isOr, cs), [])) sRest =
                depth1RemBits none sRest := by simp [depth1RemBits]
            rw [hbits_eq]
            refine (partialRestrictProb_mono hp0 hp1 U δ₀ hsat_step).trans ?_
            cases m with
            | zero =>
                simp only [depth1Measure, Option.isSome_some, ↓reduceIte] at hm_le; omega
            | succ m' =>
                have hdom_pa : ordDom (prefBase ++ αAcc) ⊆ U := by
                  intro w hw; simp only [ordDom, List.map_append, List.toFinset_append,
                    Finset.mem_union] at hw
                  rcases hw with hw1 | hw2
                  · exact hdom_base hw1
                  · exact hdom_acc hw2
                refine depth1_partial_bound hp0 hp1 m' U δ₀ (prefBase ++ αAcc) none sRest ?_
                  hdom_pa (fun _ => hU_pa) (fun _ _ _ _ h => by cases h)
                simp only [depth1Measure, Option.isSome_some, Option.isSome_none, ↓reduceIte,
                  Bool.false_eq_true] at hm_le ⊢
                omega
        | cons b brest =>
            have hzero : partialRestrictProb p U δ₀
                (fun δ => Depth1StateSat δ prefBase
                  (some (γWork, αAcc, (isOr, cs), b :: brest)) sRest) = 0 := by
              refine partialRestrictProb_eq_zero p U δ₀ (fun δ hδ ⟨α₀, _, hfol, _⟩ => ?_)
              rw [hleaf δ hδ, CanonTree.follow] at hfol; cases hfol
            rw [hzero]; positivity
      have hδ_ext : ∀ δ : Restriction n, (∀ v ∈ U, δ v = δ₀ v) →
          ∀ c : RegFormula n 0, ∀ x : Fin n → Bool,
            (∀ y, restrictBool c.eval δ_U y = !isOr) → restrictBool c.eval δ x = !isOr := by
        intro δ hδ c x hc
        have heq : restrictBool c.eval δ x =
            restrictBool c.eval δ_U (completeAssign δ x) := by
          apply RegFormula.eval_eq_of_eq_on_supp c
          intro w _
          cases hUw : δ_U w with
          | none => simp [completeAssign, hUw]
          | some b =>
              have hwu : w ∈ U := by
                by_contra hnu; simp [δ_U, hnu] at hUw
              have hbw : δ w = some b := by
                rw [hδ w hwu]; simpa [δ_U, hwu] using hUw
              simp [completeAssign, hUw, hbw]
        rw [heq]; exact hc _
      cases hfnz : firstNonZeroChild δ_U isOr Fγ.2 with
      | none =>
          have hall := firstNonZeroChild_none_spec' hfnz
          refine hfrom_leaf (fun δ hδ => (canonTree_depth1_cases δ isOr Fγ.2).1 ?_)
          unfold firstNonZeroChild
          rw [List.find?_eq_none]
          intro j _
          have hc := hall (Fγ.2.get j) (List.get_mem _ j)
          have h1 := (isConstFun_eq_true _ _).mpr (fun x => hδ_ext δ hδ _ x hc)
          simp only [List.get_eq_getElem] at h1 ⊢
          rw [h1]; decide
      | some ℓ =>
          have hspec := firstNonZeroChild_some_spec hfnz
          let ch := Fγ.2.get ℓ
          have hnot_γ : ∀ v ∈ ch.supp, v ∉ ordDom γWork := by
            intro v hv
            have h1 : v ∈ Fγ.supp := (RegFormula.mem_supp_gate isOr Fγ.2 v).mpr
              ⟨ch, List.get_mem _ ℓ, hv⟩
            dsimp only [Fγ] at h1
            rw [RegFormula.supp_restrict, restrDom_ordToRestr, Finset.mem_sdiff] at h1
            exact h1.2
          have hbef_δ : ∀ δ : Restriction n, (∀ v ∈ U, δ v = δ₀ v) →
              ∀ ℓ' : Fin Fγ.2.length, ℓ'.val < ℓ.val →
              ∀ x : Fin n → Bool, restrictBool (Fγ.2.get ℓ').eval δ x = !isOr :=
            fun δ hδ ℓ' hlt x => hδ_ext δ hδ (Fγ.2.get ℓ') x (hspec.1 ℓ' hlt)
          have h_kill_leaf : ∀ (l : Lit n), Fγ.2.get ℓ = RegFormula.lit l →
              ∀ δ : Restriction n, (∀ v ∈ U, δ v = δ₀ v) →
              ∀ b : Bool, δ l.var = some b → (if l.pos then b else !b) = isOr →
              canonTree (constChain1 δ) Fγ = .leaf := by
            intro l hch δ hδ b hδl hb_isOr
            have hnon : isConstFun (restrictBool (Fγ.2.get ℓ).eval δ) (!isOr) = false := by
              cases h : isConstFun (restrictBool (Fγ.2.get ℓ).eval δ) (!isOr) with
              | false => rfl
              | true =>
                  rw [hch, isConstFun_lit_iff] at h
                  rcases h with ⟨b', hb', hcontra⟩
                  rw [hδl, Option.some.injEq] at hb'; subst hb'
                  rw [hb_isOr] at hcontra; cases isOr <;> simp at hcontra
            have hfnz_δ := fnz_of_bef_and_nonconst ℓ (hbef_δ δ hδ) hnon
            have hct_δ : isConstFun (restrictBool (Fγ.2.get ℓ).eval δ) isOr = true := by
              rw [hch, isConstFun_lit_iff]; exact ⟨b, hδl, hb_isOr⟩
            exact (canonTree_depth1_cases δ isOr Fγ.2).2.1 ℓ hfnz_δ hct_δ
          cases hch : Fγ.2.get ℓ with
          | const c =>
              have hc_eq : c = isOr := by
                obtain ⟨x0, hx0⟩ := hspec.2
                rw [List.get_eq_getElem] at hch hx0
                rw [hch] at hx0
                simpa [restrictBool, RegFormula.eval] using hx0
              subst c
              refine hfrom_leaf (fun δ hδ => ?_)
              have hnon : isConstFun (restrictBool (Fγ.2.get ℓ).eval δ) (!isOr) = false := by
                rw [hch]; cases h : isConstFun (restrictBool (RegFormula.const isOr).eval δ) (!isOr)
                · rfl
                · rw [isConstFun_const_iff] at h; cases isOr <;> simp at h
              have hfnz_δ := fnz_of_bef_and_nonconst ℓ (hbef_δ δ hδ) hnon
              have hct_δ : isConstFun (restrictBool (Fγ.2.get ℓ).eval δ) isOr = true := by
                rw [hch]; exact (isConstFun_const_iff δ isOr isOr).mpr rfl
              exact (canonTree_depth1_cases δ isOr Fγ.2).2.1 ℓ hfnz_δ hct_δ
          | lit l =>
              have hlv_not_γ : l.var ∉ ordDom γWork := by
                apply hnot_γ l.var
                dsimp only [ch]; rw [hch]; simp [RegFormula.supp]
              by_cases hlU : l.var ∈ U
              · have hne_none : δ₀ l.var ≠ none := fun hn => hlv_not_γ (hU_γ l.var hlU hn)
                cases hδ₀l : δ₀ l.var with
                | none => exact absurd hδ₀l hne_none
                | some b₀ =>
                    have hb₀_eq : (if l.pos then b₀ else !b₀) = isOr := by
                      obtain ⟨x0, hx0⟩ := hspec.2
                      have hδUl : δ_U l.var = some b₀ := by simp [δ_U, hlU, hδ₀l]
                      simp only [List.get_eq_getElem] at hch
                      simp only [List.get_eq_getElem, hch, restrictBool, RegFormula.eval, Lit.eval,
                        completeAssign, hδUl] at hx0
                      exact hx0
                    exact hfrom_leaf (fun δ hδ =>
                      h_kill_leaf l hch δ hδ b₀ ((hδ l.var hlU).trans hδ₀l) hb₀_eq)
              · have hU_lt : U.card + 1 ≤ n := by
                  have hss : insert l.var U ⊆ Finset.univ := Finset.subset_univ _
                  have hc : (insert l.var U).card ≤ n := (Finset.card_le_card hss).trans (by simp)
                  rwa [Finset.card_insert_of_notMem hlU] at hc
                have hm_raw : 2 * (n - U.card) + 2 * sRest.length + 1 ≤ m := by
                  simpa only [depth1Measure, Option.isSome_some, ↓reduceIte] using hm_le
                have hmeas_dec : ∀ act' : Option (OrdRestr n × OrdRestr n × RegFormula n 1 × List Bool),
                    depth1Measure (insert l.var U) act' sRest < m := by
                  intro act'
                  simp only [depth1Measure, Finset.card_insert_of_notMem hlU]
                  have hact_le : (if act'.isSome then 1 else 0) ≤ 1 := by split_ifs <;> omega
                  omega
                have hsplit := partialRestrictProb_split p U δ₀
                  (fun δ => Depth1StateSat δ prefBase
                    (some (γWork, αAcc, (isOr, cs), bsCur)) sRest) hlU
                let killBit := if l.pos then isOr else !isOr
                have hkill_eval : (if l.pos then killBit else !killBit) = isOr := by
                  dsimp only [killBit]; cases l.pos <;> cases isOr <;> rfl
                have hnone_branch : ∀ δ : Restriction n, (∀ v ∈ insert l.var U,
                    δ v = Function.update δ₀ l.var none v) →
                    canonTree (constChain1 δ) Fγ =
                      .branch l.var
                        (canonTree (constChain1 δ) (Fγ.restrict (singleRestr l.var false)))
                        (canonTree (constChain1 δ) (Fγ.restrict (singleRestr l.var true))) := by
                  intro δ hδ
                  have hδ_U : ∀ v ∈ U, δ v = δ₀ v := fun v hv => by
                    have hne : v ≠ l.var := fun h => hlU (h ▸ hv)
                    simpa [hne] using hδ v (Finset.mem_insert_of_mem hv)
                  have hδnone : δ l.var = none := by
                    have := hδ l.var (Finset.mem_insert_self l.var U)
                    simpa using this
                  have hnon : isConstFun (restrictBool (Fγ.2.get ℓ).eval δ) (!isOr) = false := by
                    cases h : isConstFun (restrictBool (Fγ.2.get ℓ).eval δ) (!isOr) with
                    | false => rfl
                    | true =>
                        rw [hch, isConstFun_lit_iff] at h
                        rcases h with ⟨b', hb', _⟩
                        rw [hδnone] at hb'; cases hb'
                  have hfnz_δ := fnz_of_bef_and_nonconst ℓ (hbef_δ δ hδ_U) hnon
                  exact (canonTree_depth1_cases δ isOr Fγ.2).2.2 ℓ l hfnz_δ hch hδnone
                have hdom_ins : ordDom prefBase ⊆ insert l.var U :=
                  Finset.Subset.trans hdom_base (Finset.subset_insert _ _)
                have hact_some_inv : ∀ b : Bool,
                    ordDom γWork ⊆ insert l.var U ∧ ordDom αAcc ⊆ insert l.var U ∧
                    (∀ u ∈ insert l.var U,
                      Function.update δ₀ l.var (some b) u = none → u ∈ ordDom γWork) ∧
                    (∀ u ∈ insert l.var U,
                      Function.update δ₀ l.var (some b) u = none → u ∈ ordDom (prefBase ++ αAcc)) := by
                  intro b
                  refine ⟨Finset.Subset.trans hdom_γ (Finset.subset_insert _ _),
                    Finset.Subset.trans hdom_acc (Finset.subset_insert _ _), ?_, ?_⟩
                  · intro u hu hn
                    rcases Finset.mem_insert.mp hu with rfl | huU
                    · simp at hn
                    · have hne : u ≠ l.var := fun h => hlU (h ▸ huU)
                      rw [Function.update_of_ne hne] at hn; exact hU_γ u huU hn
                  · intro u hu hn
                    rcases Finset.mem_insert.mp hu with rfl | huU
                    · simp at hn
                    · have hne : u ≠ l.var := fun h => hlU (h ▸ huU)
                      rw [Function.update_of_ne hne] at hn; exact hU_pa u huU hn
                have hrem_f :
                    partialRestrictProb p (insert l.var U) (Function.update δ₀ l.var (some false))
                      (fun δ => Depth1StateSat δ prefBase
                        (some (γWork, αAcc, (isOr, cs), bsCur)) sRest) ≤
                        (2 * p) ^ depth1RemBits (some (γWork, αAcc, (isOr, cs), bsCur)) sRest := by
                  cases m with
                  | zero => omega
                  | succ m' =>
                      exact depth1_partial_bound hp0 hp1 m' (insert l.var U)
                        (Function.update δ₀ l.var (some false)) prefBase
                        (some (γWork, αAcc, (isOr, cs), bsCur)) sRest
                        (Nat.le_of_lt_succ (hmeas_dec (some (γWork, αAcc, (isOr, cs), bsCur))))
                        hdom_ins (fun h => by cases h) (fun _ _ _ _ heq => by
                          rcases Option.some.inj heq with ⟨rfl, rfl, rfl, rfl⟩
                          exact hact_some_inv false)
                have hrem_t :
                    partialRestrictProb p (insert l.var U) (Function.update δ₀ l.var (some true))
                      (fun δ => Depth1StateSat δ prefBase
                        (some (γWork, αAcc, (isOr, cs), bsCur)) sRest) ≤
                        (2 * p) ^ depth1RemBits (some (γWork, αAcc, (isOr, cs), bsCur)) sRest := by
                  cases m with
                  | zero => omega
                  | succ m' =>
                      exact depth1_partial_bound hp0 hp1 m' (insert l.var U)
                        (Function.update δ₀ l.var (some true)) prefBase
                        (some (γWork, αAcc, (isOr, cs), bsCur)) sRest
                        (Nat.le_of_lt_succ (hmeas_dec (some (γWork, αAcc, (isOr, cs), bsCur))))
                        hdom_ins (fun h => by cases h) (fun _ _ _ _ heq => by
                          rcases Option.some.inj heq with ⟨rfl, rfl, rfl, rfl⟩
                          exact hact_some_inv true)
                cases bsCur with
                | nil =>
                    have hnone_zero :
                        partialRestrictProb p (insert l.var U) (Function.update δ₀ l.var none)
                          (fun δ => Depth1StateSat δ prefBase
                            (some (γWork, αAcc, (isOr, cs), [])) sRest) = 0 := by
                      refine partialRestrictProb_eq_zero p (insert l.var U)
                        (Function.update δ₀ l.var none) (fun δ hδ ⟨α₀, _, hfol, _⟩ => ?_)
                      rw [hnone_branch δ hδ, CanonTree.follow] at hfol; cases hfol
                    rw [hsplit, hnone_zero, mul_zero, zero_add]
                    calc
                      ((1 - p) / 2) * partialRestrictProb p (insert l.var U)
                            (Function.update δ₀ l.var (some false)) _ +
                        ((1 - p) / 2) * partialRestrictProb p (insert l.var U)
                            (Function.update δ₀ l.var (some true)) _
                          ≤ ((1 - p) / 2) *
                              (2 * p) ^ depth1RemBits (some (γWork, αAcc, (isOr, cs), [])) sRest +
                            ((1 - p) / 2) *
                              (2 * p) ^ depth1RemBits (some (γWork, αAcc, (isOr, cs), [])) sRest := by
                            gcongr
                      _ = (1 - p) * (2 * p) ^ depth1RemBits (some (γWork, αAcc, (isOr, cs), [])) sRest := by
                            ring
                      _ ≤ 1 * (2 * p) ^ depth1RemBits (some (γWork, αAcc, (isOr, cs), [])) sRest := by
                            apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
                      _ = (2 * p) ^ depth1RemBits (some (γWork, αAcc, (isOr, cs), [])) sRest := one_mul _
                | cons b brest =>
                    have hnone_step : ∀ δ : Restriction n,
                        (∀ v ∈ insert l.var U, δ v = Function.update δ₀ l.var none v) →
                        Depth1StateSat δ prefBase
                          (some (γWork, αAcc, (isOr, cs), b :: brest)) sRest →
                        Depth1StateSat δ prefBase
                          (some (γWork ++ [(l.var, b)], αAcc ++ [(l.var, b)], (isOr, cs), brest)) sRest := by
                      intro δ hδ ⟨α₀, αs, hfol, hrest⟩
                      rw [hnone_branch δ hδ] at hfol
                      have hstep_sub :
                          ((canonTree (constChain1 δ) (Fγ.restrict (singleRestr l.var b))).follow brest).map
                            ((l.var, b) :: ·) = some α₀ := by
                        cases b <;> simpa [CanonTree.follow] using hfol
                      obtain ⟨α', hα', rfl⟩ := Option.map_eq_some_iff.mp hstep_sub
                      have hFγ_eq : Fγ.restrict (singleRestr l.var b) =
                          (RegFormula.gate isOr cs).restrict (ordToRestr (γWork ++ [(l.var, b)])) := by
                        dsimp only [Fγ]
                        rw [RegFormula.restrict_restrict, ordToRestr_append]
                        rfl
                      rw [hFγ_eq] at hα'
                      refine ⟨α', αs, hα', ?_⟩
                      simpa [List.append_assoc] using hrest
                    have hnone_bound :
                        partialRestrictProb p (insert l.var U) (Function.update δ₀ l.var none)
                          (fun δ => Depth1StateSat δ prefBase
                            (some (γWork, αAcc, (isOr, cs), b :: brest)) sRest) ≤
                            (2 * p) ^ depth1RemBits
                              (some (γWork ++ [(l.var, b)], αAcc ++ [(l.var, b)], (isOr, cs), brest)) sRest := by
                      refine (partialRestrictProb_mono hp0 hp1 (insert l.var U)
                        (Function.update δ₀ l.var none) hnone_step).trans ?_
                      cases m with
                      | zero => omega
                      | succ m' =>
                          refine depth1_partial_bound hp0 hp1 m' (insert l.var U)
                            (Function.update δ₀ l.var none) prefBase
                            (some (γWork ++ [(l.var, b)], αAcc ++ [(l.var, b)], (isOr, cs), brest)) sRest
                            (Nat.le_of_lt_succ
                              (hmeas_dec (some (γWork ++ [(l.var, b)], αAcc ++ [(l.var, b)], (isOr, cs), brest))))
                            hdom_ins (fun h => by cases h) (fun _ _ _ _ heq => ?_)
                          rcases Option.some.inj heq with ⟨rfl, rfl, rfl, rfl⟩
                          have hmem_pair : ∀ (xs : OrdRestr n) (w : Fin n),
                              w ∈ ordDom (xs ++ [(l.var, b)]) ↔ w ∈ ordDom xs ∨ w = l.var := by
                            intro xs w
                            simp [ordDom, or_comm]
                          refine ⟨fun w hw => ?_, fun w hw => ?_, fun u hu hn => ?_, fun u hu hn => ?_⟩
                          · rcases (hmem_pair γWork w).mp hw with hw' | rfl
                            · exact Finset.mem_insert_of_mem (hdom_γ hw')
                            · exact Finset.mem_insert_self _ _
                          · rcases (hmem_pair αAcc w).mp hw with hw' | rfl
                            · exact Finset.mem_insert_of_mem (hdom_acc hw')
                            · exact Finset.mem_insert_self _ _
                          · rcases Finset.mem_insert.mp hu with rfl | huU
                            · exact (hmem_pair γWork l.var).mpr (Or.inr rfl)
                            · have hne : u ≠ l.var := fun h => hlU (h ▸ huU)
                              rw [Function.update_of_ne hne] at hn
                              exact (hmem_pair γWork u).mpr (Or.inl (hU_γ u huU hn))
                          · rcases Finset.mem_insert.mp hu with rfl | huU
                            · rw [← List.append_assoc]
                              exact (hmem_pair (prefBase ++ αAcc) l.var).mpr (Or.inr rfl)
                            · have hne : u ≠ l.var := fun h => hlU (h ▸ huU)
                              rw [Function.update_of_ne hne] at hn
                              rw [← List.append_assoc]
                              exact (hmem_pair (prefBase ++ αAcc) u).mpr (Or.inl (hU_pa u huU hn))
                    have hkill_zero :
                        partialRestrictProb p (insert l.var U) (Function.update δ₀ l.var (some killBit))
                          (fun δ => Depth1StateSat δ prefBase
                            (some (γWork, αAcc, (isOr, cs), b :: brest)) sRest) = 0 := by
                      refine partialRestrictProb_eq_zero p (insert l.var U)
                        (Function.update δ₀ l.var (some killBit)) (fun δ hδ ⟨α₀, _, hfol, _⟩ => ?_)
                      have hδ_U : ∀ v ∈ U, δ v = δ₀ v := fun v hv => by
                        have hne : v ≠ l.var := fun h => hlU (h ▸ hv)
                        simpa [hne] using hδ v (Finset.mem_insert_of_mem hv)
                      have hδk : δ l.var = some killBit := by
                        have := hδ l.var (Finset.mem_insert_self l.var U)
                        simpa using this
                      rw [h_kill_leaf l hch δ hδ_U killBit hδk hkill_eval, CanonTree.follow] at hfol
                      cases hfol
                    let R := depth1RemBits
                      (some (γWork ++ [(l.var, b)], αAcc ++ [(l.var, b)], (isOr, cs), brest)) sRest
                    have hR_succ : depth1RemBits
                        (some (γWork, αAcc, (isOr, cs), b :: brest)) sRest = R + 1 := by
                      simp [R, depth1RemBits]; ring
                    have hrem_other :
                        ((1 - p) / 2) * partialRestrictProb p (insert l.var U)
                            (Function.update δ₀ l.var (some false))
                            (fun δ => Depth1StateSat δ prefBase
                              (some (γWork, αAcc, (isOr, cs), b :: brest)) sRest) +
                          ((1 - p) / 2) * partialRestrictProb p (insert l.var U)
                            (Function.update δ₀ l.var (some true))
                            (fun δ => Depth1StateSat δ prefBase
                              (some (γWork, αAcc, (isOr, cs), b :: brest)) sRest) ≤
                          ((1 - p) / 2) * (2 * p) ^ (R + 1) := by
                      rw [← hR_succ]
                      cases hkb : killBit
                      · have hkill_f :
                            partialRestrictProb p (insert l.var U)
                              (Function.update δ₀ l.var (some false))
                              (fun δ => Depth1StateSat δ prefBase
                                (some (γWork, αAcc, (isOr, cs), b :: brest)) sRest) = 0 :=
                          hkb ▸ hkill_zero
                        rw [hkill_f, mul_zero, zero_add]
                        exact mul_le_mul_of_nonneg_left hrem_t (by linarith)
                      · have hkill_t :
                            partialRestrictProb p (insert l.var U)
                              (Function.update δ₀ l.var (some true))
                              (fun δ => Depth1StateSat δ prefBase
                                (some (γWork, αAcc, (isOr, cs), b :: brest)) sRest) = 0 :=
                          hkb ▸ hkill_zero
                        rw [hkill_t, mul_zero, add_zero]
                        exact mul_le_mul_of_nonneg_left hrem_f (by linarith)
                    calc
                      partialRestrictProb p U δ₀
                            (fun δ => Depth1StateSat δ prefBase
                              (some (γWork, αAcc, (isOr, cs), b :: brest)) sRest)
                          = p * partialRestrictProb p (insert l.var U) (Function.update δ₀ l.var none) _ +
                              (((1 - p) / 2) * partialRestrictProb p (insert l.var U)
                                  (Function.update δ₀ l.var (some false)) _ +
                                ((1 - p) / 2) * partialRestrictProb p (insert l.var U)
                                  (Function.update δ₀ l.var (some true)) _) := by
                            rw [hsplit]; ring
                      _ ≤ p * (2 * p) ^ R + ((1 - p) / 2) * (2 * p) ^ (R + 1) := by
                            gcongr
                      _ = (2 * p) ^ R * (p * (2 - p)) := by rw [pow_succ]; ring
                      _ ≤ (2 * p) ^ R * (2 * p) := by
                            apply mul_le_mul_of_nonneg_left _ (by positivity)
                            nlinarith
                      _ = (2 * p) ^ (R + 1) := by rw [pow_succ]
                      _ = (2 * p) ^ depth1RemBits
                            (some (γWork, αAcc, (isOr, cs), b :: brest)) sRest := by rw [hR_succ]
  termination_by m

/-- **Repaired Lemma 28 (Rossman 2019, Depth-1 Serial Switching without Disjointness):**
For any list of valid depth-1 serial switching steps `steps : List (SerialStep n 1)` and any
`ps : Fin 1 → ℝ` with `ps 0 ∈ [0, 1]`,
`chainProb ps (fun δs => ∃ αs, SerialSat δs [] steps αs) ≤ (2 * ps 0) ^ ∑ st, st.branchBits.length`.
This avoids Rossman's false `V₁ ∩ V₂ = ∅` assertion completely by conditioning coordinate-by-coordinate. -/
theorem rossman19_lemma28_depth1_serial {n : ℕ} {ps : Fin 1 → ℝ}
    (h0 : 0 ≤ ps 0) (h1 : ps 0 ≤ 1)
    (steps : List (SerialStep n 1)) (_hval : SerialStepsValid 1 steps 0) :
    chainProb ps (fun δs => ∃ αs, SerialSat δs [] steps αs) ≤
      (2 * ps 0) ^ (steps.map (·.branchBits.length)).sum := by
  rw [chainProb_fin1_eq_restrictProb]
  let δ₀ : Restriction n := emptyRestr
  rw [← partialRestrictProb_empty (ps 0) δ₀]
  have hbound := depth1_partial_bound h0 h1 (depth1Measure ∅ none steps) ∅ δ₀ [] none steps
    (le_refl _) (by simp [ordDom]) (fun _ _ hu => absurd hu (Finset.notMem_empty _))
    (fun _ _ _ _ h => by cases h)
  simpa [Depth1StateSat, depth1RemBits] using hbound

/-- **Refutation of Rossman (2019) Lemma 28 Disjoint-Variables Claim (`V₁ ∩ V₂ = ∅`):**
On `n = 3` variables, `F₁ = AND(x₀, x₁)` and `F₂ = OR(x₂, x₀)` satisfy `SerialStepsValid 1 [st₁, st₂] 0`
with `st₁.branchBits = [true, false]` and `st₂ = ⟨F₂, [true], [false, false]⟩` AND `SerialSat`
simultaneously under `emptyRestr`, even though `0 ∈ F₁.supp ∩ F₂.supp` (`V₁ ∩ V₂ ≠ ∅`). -/
theorem rossman19_lemma28_disjoint_claim_refutation :
    let F₁ : RegFormula 3 1 := RegFormula.gate false [RegFormula.lit ⟨0, true⟩, RegFormula.lit ⟨1, true⟩]
    let F₂ : RegFormula 3 1 := RegFormula.gate true [RegFormula.lit ⟨2, true⟩, RegFormula.lit ⟨0, true⟩]
    let st₁ : SerialStep 3 1 := ⟨F₁, [true, false], []⟩
    let st₂ : SerialStep 3 1 := ⟨F₂, [true], [false, false]⟩
    (0 ∈ F₁.supp ∩ F₂.supp) ∧
    SerialStepsValid 1 [st₁, st₂] 0 ∧
    (∃ αs : List (OrdRestr 3),
      SerialSat (constChain1 (emptyRestr : Restriction 3)) [] [st₁, st₂] αs) := by
  intro F₁ F₂ st₁ st₂
  have hmem0 : 0 ∈ F₁.supp ∩ F₂.supp := by
    rw [Finset.mem_inter]
    refine ⟨(RegFormula.mem_supp_gate false _ 0).mpr
        ⟨RegFormula.lit ⟨0, true⟩, List.mem_cons_self .., by simp [RegFormula.supp]⟩,
      (RegFormula.mem_supp_gate true _ 0).mpr
        ⟨RegFormula.lit ⟨0, true⟩, List.mem_cons_of_mem _ (List.mem_cons_self ..),
          by simp [RegFormula.supp]⟩⟩
  have hval : SerialStepsValid 1 [st₁, st₂] 0 := ⟨by decide, rfl, ⟨by decide, rfl, trivial⟩⟩
  let δ : Restriction 3 := emptyRestr
  have hnone : ∀ v : Fin 3, δ v = none := fun _ => rfl
  have hlit_ne : ∀ (l : Lit 3) (c : Bool),
      isConstFun (restrictBool (RegFormula.lit l).eval δ) c = false := by
    intro l c; rw [Bool.eq_false_iff]; intro h
    have := (isConstFun_eq_true _ _).mp h (fun _ => l.pos != c)
    simp [δ, restrictBool, RegFormula.eval, Lit.eval, completeAssign, emptyRestr] at this
    cases l.pos <;> cases c <;> simp at this
  have hfnz1 : firstNonZeroChild δ false F₁.2 = some ⟨0, by simp [F₁]⟩ :=
    fnz_of_bef_and_nonconst ⟨0, by simp [F₁]⟩
      (fun j hj => by change j.val < 0 at hj; omega) (hlit_ne ⟨0, true⟩ true)
  have htree1 : canonTree (constChain1 δ) F₁ =
      .branch 0 (canonTree (constChain1 δ) (F₁.restrict (singleRestr 0 false)))
        (canonTree (constChain1 δ) (F₁.restrict (singleRestr 0 true))) :=
    (canonTree_depth1_cases δ false F₁.2).2.2 ⟨0, by simp [F₁]⟩ ⟨0, true⟩ hfnz1 rfl (hnone 0)
  let cs₁' : List (RegFormula 3 0) := [RegFormula.const true, RegFormula.lit ⟨1, true⟩]
  have hF1' : F₁.restrict (singleRestr 0 true) = RegFormula.gate false cs₁' := rfl
  have hfnz1' : firstNonZeroChild δ false cs₁' = some ⟨1, by decide⟩ :=
    fnz_of_bef_and_nonconst ⟨1, by decide⟩
      (fun j hj x => by
        have hlt : j.val < 1 := hj
        have : j = ⟨0, by decide⟩ := Fin.ext (by simp only; omega)
        subst this; rfl)
      (hlit_ne ⟨1, true⟩ true)
  have htree1' := (canonTree_depth1_cases δ false cs₁').2.2 ⟨1, by decide⟩ ⟨1, true⟩ hfnz1' rfl (hnone 1)
  let cs₁'' : List (RegFormula 3 0) := [RegFormula.const true, RegFormula.const false]
  have hF1'' : (RegFormula.gate false cs₁').restrict (singleRestr 1 false) = RegFormula.gate false cs₁'' := rfl
  have hfnz1'' : firstNonZeroChild δ false cs₁'' = some ⟨1, by decide⟩ :=
    fnz_of_bef_and_nonconst ⟨1, by decide⟩
      (fun j hj x => by
        have hlt : j.val < 1 := hj
        have : j = ⟨0, by decide⟩ := Fin.ext (by simp only; omega)
        subst this; rfl)
      (by simp [Bool.eq_false_iff, isConstFun_eq_true, restrictBool, RegFormula.eval, cs₁''])
  have htree1'' : canonTree (constChain1 δ) (RegFormula.gate false cs₁'') = .leaf :=
    (canonTree_depth1_cases δ false cs₁'').2.1 ⟨1, by decide⟩ hfnz1''
      ((isConstFun_const_iff δ false false).mpr rfl)
  have hfol1 : (canonTree (constChain1 δ) F₁).follow [true, false] = some [(0, true), (1, false)] := by
    rw [htree1, CanonTree.follow, hF1', htree1', CanonTree.follow, hF1'', htree1'', CanonTree.follow]
    rfl
  have hstars0 : (0 : Fin 3) ∈ stars (chainCum (constChain1 δ)) := by
    rw [chainCum_constChain1]; simp [stars, δ, emptyRestr]
  have hstars1 : (1 : Fin 3) ∈ stars (chainCum (constChain1 δ)) := by
    rw [chainCum_constChain1]; simp [stars, δ, emptyRestr]
  have hov : ordOverwrite (stars (chainCum (constChain1 δ))) [(0, true), (1, false)] [false, false] =
      [(0, false), (1, false)] := by
    simp [ordOverwrite, hstars0, hstars1]
  let cs₂' : List (RegFormula 3 0) := [RegFormula.lit ⟨2, true⟩, RegFormula.const false]
  have hF2' : F₂.restrict (ordToRestr [(0, false), (1, false)]) = RegFormula.gate true cs₂' := rfl
  have hfnz2 : firstNonZeroChild δ true cs₂' = some ⟨0, by decide⟩ :=
    fnz_of_bef_and_nonconst ⟨0, by decide⟩
      (fun j hj => by change j.val < 0 at hj; omega) (hlit_ne ⟨2, true⟩ false)
  have htree2 := (canonTree_depth1_cases δ true cs₂').2.2 ⟨0, by decide⟩ ⟨2, true⟩ hfnz2 rfl (hnone 2)
  let cs₂'' : List (RegFormula 3 0) := [RegFormula.const true, RegFormula.const false]
  have hF2'' : (RegFormula.gate true cs₂').restrict (singleRestr 2 true) = RegFormula.gate true cs₂'' := rfl
  have hfnz2'' : firstNonZeroChild δ true cs₂'' = some ⟨0, by decide⟩ :=
    fnz_of_bef_and_nonconst ⟨0, by decide⟩ (fun j hj => by change j.val < 0 at hj; omega)
      (by simp [Bool.eq_false_iff, isConstFun_eq_true, restrictBool, RegFormula.eval, cs₂''])
  have htree2'' : canonTree (constChain1 δ) (RegFormula.gate true cs₂'') = .leaf :=
    (canonTree_depth1_cases δ true cs₂'').2.1 ⟨0, by decide⟩ hfnz2''
      ((isConstFun_const_iff δ true true).mpr rfl)
  have hfol2 : (canonTree (constChain1 δ)
      (F₂.restrict (ordToRestr
        (ordOverwrite (stars (chainCum (constChain1 δ))) [(0, true), (1, false)] [false, false])))).follow
        [true] = some [(2, true)] := by
    rw [hov, hF2', htree2, CanonTree.follow, hF2'', htree2'', CanonTree.follow]
    rfl
  refine ⟨hmem0, hval, [[(0, true), (1, false)], [(2, true)]], ?_, ?_, trivial⟩
  · change (canonTree (constChain1 δ)
      (F₁.restrict (ordToRestr (ordOverwrite _ [] [])))).follow [true, false] = _
    rw [show ordOverwrite (stars (chainCum (constChain1 δ))) [] [] = [] from rfl,
      show ordToRestr ([] : OrdRestr 3) = emptyRestr from rfl, RegFormula.restrict_emptyRestr]
    exact hfol1
  · exact hfol2

/-- Product-form criticality upper bound from Theorem 3:
`8 * (8 e²)^d * ∏ i : Fin d, (ln (fanins i.succ) + 1)` (`8` at `d = 0`). -/
noncomputable def rossmanProdCriticalityBound {d : ℕ} (fanins : Fin (d + 1) → ℕ) : ℝ :=
  8 * (8 * Real.exp 1 ^ 2) ^ d * ∏ i : Fin d, (Real.log (fanins i.succ : ℝ) + 1)

/-- Explicit closed-form criticality upper bound from Rossman Theorem 3:
`8 * (8 e²)^d * ((1 / d) ln s + 1)^d` (evaluating cleanly to `8` at `d = 0`). -/
noncomputable def rossmanRegularCriticalityBound (d s : ℕ) : ℝ :=
  8 * (8 * Real.exp 1 ^ 2) ^ d * ((1 / (d : ℝ)) * Real.log (s : ℝ) + 1) ^ d

/- Explicit intermediate random-restriction chain parameters `p₁ = 1 / (4e)` and
`p_{i+1} = 1 / (8 e² (ln m_{i+1} + 1))` for `1 ≤ i`. -/
private noncomputable def midChainPs {d : ℕ} (fanins : Fin d → ℕ) : Fin d → ℝ :=
  fun i =>
    if i.val = 0 then 1 / (4 * Real.exp 1)
    else 1 / (8 * Real.exp 1 ^ 2 * (Real.log (fanins i : ℝ) + 1))

private theorem midChainPs_init {d : ℕ} (fanins : Fin (d + 1) → ℕ) :
    Fin.init (midChainPs fanins) = midChainPs (Fin.init fanins) := by
  funext i; rfl

private theorem midChainPs_bounds {d : ℕ} (fanins : Fin d → ℕ) (hm : ∀ i, 1 ≤ fanins i) :
    (∀ i, 0 ≤ midChainPs fanins i) ∧ (∀ i, midChainPs fanins i ≤ 1) := by
  have he1 : 1 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  constructor
  · intro i
    dsimp only [midChainPs]
    have hlog : 0 ≤ Real.log (fanins i : ℝ) := Real.log_nonneg (by exact_mod_cast hm i)
    split_ifs <;> positivity
  · intro i
    dsimp only [midChainPs]
    have hlog : 0 ≤ Real.log (fanins i : ℝ) := Real.log_nonneg (by exact_mod_cast hm i)
    split_ifs
    · rw [div_le_one (by positivity)]; linarith
    · rw [div_le_one (by positivity)]
      have he2 : 1 ≤ Real.exp 1 ^ 2 := by nlinarith
      nlinarith

private theorem serialSwitchingHyp_midChainPs {n : ℕ} :
    ∀ (k : ℕ) (fanins : Fin (k + 1) → ℕ), (∀ i, 1 ≤ fanins i) →
      SerialSwitchingHyp (fun F : RegFormula n (k + 1) => F.IsRegular fanins)
        (midChainPs fanins)
  | 0, fanins, hm => by
      intro subSteps _ hval
      have h0 : 0 ≤ midChainPs fanins 0 := (midChainPs_bounds fanins hm).1 0
      have h1 : midChainPs fanins 0 ≤ 1 := (midChainPs_bounds fanins hm).2 0
      have h28 := rossman19_lemma28_depth1_serial h0 h1 subSteps hval
      have hmul : 2 * midChainPs fanins 0 = 1 / (2 * Real.exp 1) := by
        simp only [midChainPs, Fin.val_zero, ↓reduceIte]
        field_simp [ne_of_gt (Real.exp_pos 1)]; ring
      rwa [hmul] at h28
  | k + 1, fanins, hm => by
      intro subSteps hreg hval
      have hm_init : ∀ i : Fin (k + 1), 1 ≤ Fin.init fanins i := fun i => hm i.castSucc
      have hih := serialSwitchingHyp_midChainPs (n := n) k (Fin.init fanins) hm_init
      rw [← midChainPs_init fanins] at hih
      have h0 := (midChainPs_bounds fanins hm).1
      have h1 := (midChainPs_bounds fanins hm).2
      have hm_last : 1 ≤ fanins (Fin.last (k + 1)) := hm (Fin.last (k + 1))
      have hfan : ∀ st ∈ subSteps, st.formula.2.length ≤ fanins (Fin.last (k + 1)) := by
        intro st hst; exact le_of_eq (hreg st hst).1
      have hP : ∀ st ∈ subSteps, ∀ c ∈ st.formula.2, c.IsRegular (Fin.init fanins) := by
        intro st hst c hc; exact (hreg st hst).2 c hc
      have h27 := rossman19_prop27_serial_switching hm_last h0 h1 hih subSteps hval hfan hP
      have hlast : midChainPs fanins (Fin.last (k + 1)) =
          1 / (8 * Real.exp 1 ^ 2 * (Real.log (fanins (Fin.last (k + 1)) : ℝ) + 1)) := by
        simp [midChainPs]
      have hlog_pos : 0 < Real.log (fanins (Fin.last (k + 1)) : ℝ) + 1 := by
        have := Real.log_nonneg (by exact_mod_cast hm_last : (1 : ℝ) ≤ fanins (Fin.last (k + 1)))
        linarith
      have hbase : 4 * Real.exp 1 * midChainPs fanins (Fin.last (k + 1)) *
          (Real.log (fanins (Fin.last (k + 1)) : ℝ) + 1) = 1 / (2 * Real.exp 1) := by
        rw [hlast]
        field_simp [ne_of_gt (Real.exp_pos 1), ne_of_gt hlog_pos]
        ring
      rwa [hbase] at h27

private theorem canonTree_starDepth_le_supp {n d : ℕ} :
    ∀ {τ : CanonTree n} {ρ : Restriction n} {F : RegFormula n d},
      τ.Valid ρ F → τ.starDepth ≤ F.supp.card
  | .leaf, _, _, _ => by simp [CanonTree.starDepth]
  | .fix v b next, ρ, F, ⟨_, _, hnext⟩ => by
      simp only [CanonTree.starDepth]
      have h1 := canonTree_starDepth_le_supp hnext
      rw [RegFormula.supp_restrict] at h1
      exact h1.trans (Finset.card_le_card Finset.sdiff_subset)
  | .branch v lo hi, ρ, F, ⟨hv, _, hlo, hhi⟩ => by
      have hcard_lt : (F.restrict (singleRestr v false)).supp.card < F.supp.card := by
        rw [RegFormula.supp_restrict, restrDom_singleRestr,
          Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hv), Finset.card_singleton]
        exact Nat.sub_lt (Finset.card_pos.mpr ⟨v, hv⟩) zero_lt_one
      have hcard_lt2 : (F.restrict (singleRestr v true)).supp.card < F.supp.card := by
        rw [RegFormula.supp_restrict, restrDom_singleRestr,
          Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hv), Finset.card_singleton]
        exact Nat.sub_lt (Finset.card_pos.mpr ⟨v, hv⟩) zero_lt_one
      have hl := canonTree_starDepth_le_supp hlo
      have hr := canonTree_starDepth_le_supp hhi
      simp only [CanonTree.starDepth]
      omega

private theorem sum_half_pow_range_le_two (m : ℕ) :
    ∑ k ∈ Finset.range m, ((1 : ℝ) / 2) ^ k ≤ 2 := by
  have heq : ∑ k ∈ Finset.range m, ((1 : ℝ) / 2) ^ k = 2 - 2 * ((1 : ℝ) / 2) ^ m := by
    induction m with
    | zero => norm_num
    | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [heq]
  have hnn : 0 ≤ 2 * ((1 : ℝ) / 2) ^ m := by positivity
  linarith

private theorem sum_Icc_half_mul_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {t N : ℕ} (ht : 1 ≤ t) :
    ∑ u ∈ Finset.Icc t N, (q / 2) ^ u ≤ q ^ t := by
  by_cases hN : N < t
  · have hemp : Finset.Icc t N = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    positivity
  · have htN : t ≤ N := by omega
    have hshift :
        ∑ u ∈ Finset.Icc t N, (q / 2) ^ u =
          (q / 2) ^ t * ∑ k ∈ Finset.range (N + 1 - t), (q / 2) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun u _ => u - t) ?_ ?_ ?_ ?_
      · intro u hu; simp only [Finset.mem_Icc, Finset.mem_range] at hu ⊢; omega
      · intro u₁ hu₁ u₂ hu₂ h; simp only [Finset.mem_Icc] at hu₁ hu₂; omega
      · intro k hk; simp only [Finset.mem_range] at hk
        exact ⟨k + t, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro u hu; simp only [Finset.mem_Icc] at hu
        rw [← pow_add, Nat.add_sub_cancel' hu.1]
    have hsub : ∑ k ∈ Finset.range (N + 1 - t), (q / 2) ^ k ≤ 2 := by
      calc
        ∑ k ∈ Finset.range (N + 1 - t), (q / 2) ^ k
            ≤ ∑ k ∈ Finset.range (N + 1 - t), ((1 : ℝ) / 2) ^ k := by
              apply Finset.sum_le_sum; intro k _
              exact pow_le_pow_left₀ (by positivity) (by linarith) k
        _ ≤ 2 := sum_half_pow_range_le_two _
    have hpow2 : (2 : ℝ) ≤ (2 : ℝ) ^ t := by
      have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ t := pow_le_pow_right₀ (by norm_num) ht
      simpa using this
    calc
      ∑ u ∈ Finset.Icc t N, (q / 2) ^ u
          = (q / 2) ^ t * ∑ k ∈ Finset.range (N + 1 - t), (q / 2) ^ k := hshift
      _ ≤ (q / 2) ^ t * 2 := mul_le_mul_of_nonneg_left hsub (by positivity)
      _ = q ^ t * (2 / (2 : ℝ) ^ t) := by rw [div_pow]; ring
      _ ≤ q ^ t * 1 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [div_le_one (by positivity)]; exact hpow2
      _ = q ^ t := mul_one _

private theorem prod_midChainPs {d : ℕ} (fanins : Fin (d + 1) → ℕ) :
    (∏ i : Fin (d + 1), midChainPs fanins i) =
      (1 / (4 * Real.exp 1)) *
        ∏ j : Fin d, 1 / (8 * Real.exp 1 ^ 2 * (Real.log (fanins j.succ : ℝ) + 1)) := by
  rw [Fin.prod_univ_succ]
  refine congr_arg₂ (· * ·) (by simp [midChainPs]) ?_
  apply Finset.prod_congr rfl; intro j _
  simp [midChainPs]

/-- **Product-Form Criticality of Regular Formulas (Rossman 2019, Theorem 3):**
Every regular depth-`(d + 1)` formula `F : RegFormula n (d + 1)` with fan-ins `fanins` (`≥ 1`)
is `(8 * (8 e²)^d * ∏ i : Fin d, (ln (fanins i.succ) + 1))`-critical. -/
theorem rossman19_theorem3_product_criticality {n d : ℕ}
    (fanins : Fin (d + 1) → ℕ) (hm : ∀ i, 1 ≤ fanins i)
    (F : RegFormula n (d + 1)) (hreg : F.IsRegular fanins) :
    IsCritical F.eval (rossmanProdCriticalityBound fanins) := by
  cases d with
  | zero =>
      have hlam_eq : rossmanProdCriticalityBound fanins = 8 := by
        simp [rossmanProdCriticalityBound]
      rw [hlam_eq]
      refine ⟨by norm_num, fun p hp0 hp1 t => ?_⟩
      cases t with
      | zero => simpa using restrictProb_le_one hp0 hp1 _
      | succ t' =>
          by_cases hbig : 1 ≤ p * 8
          · exact (restrictProb_le_one hp0 hp1 _).trans (one_le_pow₀ hbig)
          · push Not at hbig
            let ps : Fin 1 → ℝ := fun _ => p
            have h0 : ∀ i, 0 ≤ ps i := fun _ => hp0
            have h1 : ∀ i, ps i ≤ 1 := fun _ => hp1
            have hmarg : restrictProb p (fun ρ => t' + 1 ≤ dtDepth (restrictBool F.eval ρ)) =
                chainProb ps (fun δs => t' + 1 ≤ dtDepth (restrictBool F.eval (chainCum δs))) := by
              have hc := chainProb_cum ps (fun ρ => t' + 1 ≤ dtDepth (restrictBool F.eval ρ))
              have hprod : ∏ _i : Fin 1, p = p := by simp
              simpa [ps, hprod] using hc.symm
            have hstar :
                chainProb ps (fun δs => t' + 1 ≤ dtDepth (restrictBool F.eval (chainCum δs))) ≤
                  chainProb ps (fun δs => t' + 1 ≤ (canonTree δs F).starDepth ∧
                    (canonTree δs F).starDepth ≤ n) := by
              refine chainProb_mono h0 h1 (fun δs hle => ?_)
              have hl22 := (rossman19_lemma22_canonDTree δs F).2
              have hval := (rossman19_lemma20_canonTree_valid δs F).2
              have hsupp : (canonTree δs F).starDepth ≤ F.supp.card :=
                canonTree_starDepth_le_supp hval
              have hfn : F.supp.card ≤ n := (Finset.card_le_univ _).trans (by simp)
              exact ⟨hle.trans hl22, hsupp.trans hfn⟩
            have hsplit :
                chainProb ps (fun δs => t' + 1 ≤ (canonTree δs F).starDepth ∧
                    (canonTree δs F).starDepth ≤ n) ≤
                  ∑ u ∈ Finset.Icc (t' + 1) n, ∑ a ∈ boolLists u,
                    chainProb ps (fun δs => ∃ α, (canonTree δs F).follow a = some α) := by
              have hcov : ∀ δs : RestrChain n 1,
                  (t' + 1 ≤ (canonTree δs F).starDepth ∧ (canonTree δs F).starDepth ≤ n) →
                  ∃ u ∈ Finset.Icc (t' + 1) n, ∃ a ∈ boolLists u,
                    ∃ α, (canonTree δs F).follow a = some α := by
                intro δs ⟨hlo, hhi⟩
                obtain ⟨a, ha_len, hsome⟩ :=
                  (canonTree δs F).exists_follow_of_starDepth (canonTree δs F).starDepth rfl
                cases hf : (canonTree δs F).follow a with
                | none => rw [hf] at hsome; simp at hsome
                | some α =>
                    exact ⟨(canonTree δs F).starDepth, Finset.mem_Icc.mpr ⟨hlo, hhi⟩,
                      a, mem_boolLists.mpr ha_len, α, hf⟩
              refine (chainProb_mono h0 h1 hcov).trans ?_
              refine (chainProb_exists_le_sum h0 h1 (Finset.Icc (t' + 1) n) _).trans ?_
              apply Finset.sum_le_sum; intro u _
              exact chainProb_exists_le_sum h0 h1 (boolLists u) _
            have hterm :
                ∑ u ∈ Finset.Icc (t' + 1) n, ∑ a ∈ boolLists u,
                    chainProb ps (fun δs => ∃ α, (canonTree δs F).follow a = some α) ≤
                  ∑ u ∈ Finset.Icc (t' + 1) n, ((p * 8) / 2) ^ u := by
              apply Finset.sum_le_sum; intro u hu
              have hu1 : 1 ≤ u := by have := (Finset.mem_Icc.mp hu).1; omega
              calc
                ∑ a ∈ boolLists u, chainProb ps (fun δs => ∃ α, (canonTree δs F).follow a = some α)
                    ≤ ∑ _a ∈ boolLists u, (2 * p) ^ u := by
                      apply Finset.sum_le_sum; intro a ha
                      have ha_len : a.length = u := mem_boolLists.mp ha
                      have hmono1 :
                          chainProb ps (fun δs => ∃ α, (canonTree δs F).follow a = some α) ≤
                            chainProb ps (fun δs => ∃ αs, SerialSat δs [] [⟨F, a, []⟩] αs) := by
                        refine chainProb_mono h0 h1 (fun δs ⟨α, hα⟩ => ⟨[α], ?_, trivial⟩)
                        have hord0 : ordToRestr ([] : OrdRestr n) = emptyRestr := rfl
                        rw [ordOverwrite, hord0, RegFormula.restrict_emptyRestr]; exact hα
                      have h28 := rossman19_lemma28_depth1_serial (ps := ps) hp0 hp1 [⟨F, a, []⟩]
                        ⟨by simp [ha_len]; exact hu1, rfl, trivial⟩
                      simpa [ps, ha_len] using hmono1.trans h28
                _ = (2 : ℝ) ^ u * (2 * p) ^ u := by
                      rw [Finset.sum_const, card_boolLists, nsmul_eq_mul]; simp
                _ = ((p * 8) / 2) ^ u := by rw [← mul_pow]; congr 1; ring
            exact (hmarg.trans_le hstar).trans (hsplit.trans (hterm.trans
              (sum_Icc_half_mul_le (by positivity) (le_of_lt hbig) (by omega))))
  | succ d' =>
      let d := d' + 1
      let lamExact : ℝ := rossmanProdCriticalityBound fanins
      change IsCritical F.eval lamExact
      have he1 : 1 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hprod_ge1 : 1 ≤ ∏ i : Fin d, (Real.log (fanins i.succ : ℝ) + 1) :=
        Finset.prod_induction (fun i : Fin d => Real.log (fanins i.succ : ℝ) + 1)
          (fun x : ℝ => 1 ≤ x) (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb)
          (by norm_num) (fun i _ => by
            have := Real.log_nonneg (by exact_mod_cast hm i.succ : (1 : ℝ) ≤ fanins i.succ)
            linarith)
      have hlam_ge1 : 1 ≤ lamExact := by
        have he2 : 1 ≤ 8 * Real.exp 1 ^ 2 := by nlinarith
        have h1 : (1 : ℝ) ≤ (8 * Real.exp 1 ^ 2) ^ d := one_le_pow₀ he2
        dsimp only [lamExact, rossmanProdCriticalityBound]; nlinarith
      refine ⟨hlam_ge1, fun p hp0 hp1 t => ?_⟩
      cases t with
      | zero => simpa using restrictProb_le_one hp0 hp1 _
      | succ t' =>
          by_cases hbig : 1 ≤ p * lamExact
          · exact (restrictProb_le_one hp0 hp1 _).trans (one_le_pow₀ hbig)
          · push Not at hbig
            let fanInit := Fin.init fanins
            let psPrev := midChainPs fanInit
            have hm_init : ∀ i : Fin d, 1 ≤ fanInit i := fun i => hm i.castSucc
            let mTop := fanins (Fin.last d)
            have hm_top : 1 ≤ mTop := hm (Fin.last d)
            have hlog_top_ge1 : 1 ≤ Real.log (mTop : ℝ) + 1 := by
              have := Real.log_nonneg (by exact_mod_cast hm_top : (1 : ℝ) ≤ mTop); linarith
            let pLast : ℝ := p * lamExact / (16 * Real.exp 1 * (Real.log (mTop : ℝ) + 1))
            let ps : Fin (d + 1) → ℝ := Fin.snoc psPrev pLast
            have hpLast_nn : 0 ≤ pLast := by dsimp only [pLast]; positivity
            have hpLast_le1 : pLast ≤ 1 := by
              dsimp only [pLast]
              rw [div_le_one (by positivity)]
              nlinarith
            have h0 : ∀ i, 0 ≤ ps i := fun i => by
              refine Fin.lastCases ?_ (fun j => ?_) i
              · simpa [ps] using hpLast_nn
              · simpa [ps] using (midChainPs_bounds fanInit hm_init).1 j
            have h1 : ∀ i, ps i ≤ 1 := fun i => by
              refine Fin.lastCases ?_ (fun j => ?_) i
              · simpa [ps] using hpLast_le1
              · simpa [ps] using (midChainPs_bounds fanInit hm_init).2 j
            have hprod_eq : ∏ i : Fin (d + 1), ps i = p := by
              rw [Fin.prod_univ_castSucc]
              have hinit_ps : (fun i : Fin d => ps i.castSucc) = psPrev := by
                funext i; simp [ps]
              have hlast_ps : ps (Fin.last d) = pLast := by simp [ps]
              rw [hinit_ps, hlast_ps]
              have hmid : (∏ i : Fin d, psPrev i) =
                  (1 / (4 * Real.exp 1)) *
                    ∏ j : Fin d', 1 / (8 * Real.exp 1 ^ 2 * (Real.log (fanins j.succ.castSucc : ℝ) + 1)) :=
                prod_midChainPs fanInit
              have hlam_split :
                  lamExact =
                    8 * (8 * Real.exp 1 ^ 2) ^ (d' + 1) *
                      ((∏ j : Fin d', (Real.log (fanins j.succ.castSucc : ℝ) + 1)) *
                        (Real.log (mTop : ℝ) + 1)) := by
                dsimp only [lamExact, rossmanProdCriticalityBound, d, mTop]
                rw [Fin.prod_univ_castSucc]
                rfl
              have hcancel :
                  (∏ j : Fin d', 1 / (8 * Real.exp 1 ^ 2 * (Real.log (fanins j.succ.castSucc : ℝ) + 1))) *
                    ((8 * Real.exp 1 ^ 2) ^ d' *
                      ∏ j : Fin d', (Real.log (fanins j.succ.castSucc : ℝ) + 1)) = 1 := by
                have hpow_prod :
                    (8 * Real.exp 1 ^ 2) ^ d' = ∏ _j : Fin d', (8 * Real.exp 1 ^ 2) := by
                  simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
                rw [hpow_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
                refine Finset.prod_eq_one (fun j _ => ?_)
                have hlj : 0 < Real.log (fanins j.succ.castSucc : ℝ) + 1 := by
                  have := Real.log_nonneg (by exact_mod_cast hm j.succ.castSucc :
                    (1 : ℝ) ≤ fanins j.succ.castSucc)
                  linarith
                field_simp [ne_of_gt (Real.exp_pos 1), ne_of_gt hlj]
              rw [hmid]
              dsimp only [pLast]
              rw [hlam_split]
              have hpow_step : (8 * Real.exp 1 ^ 2) ^ (d' + 1) =
                  (8 * Real.exp 1 ^ 2) * (8 * Real.exp 1 ^ 2) ^ d' := pow_succ' _ d'
              rw [hpow_step]
              calc
                1 / (4 * Real.exp 1) *
                    (∏ j : Fin d', 1 / (8 * Real.exp 1 ^ 2 * (Real.log (fanins j.succ.castSucc : ℝ) + 1))) *
                    (p * (8 * (8 * Real.exp 1 ^ 2 * (8 * Real.exp 1 ^ 2) ^ d') *
                      ((∏ j : Fin d', (Real.log (fanins j.succ.castSucc : ℝ) + 1)) *
                        (Real.log (mTop : ℝ) + 1))) /
                      (16 * Real.exp 1 * (Real.log (mTop : ℝ) + 1)))
                    = p * ((∏ j : Fin d', 1 / (8 * Real.exp 1 ^ 2 *
                          (Real.log (fanins j.succ.castSucc : ℝ) + 1))) *
                        ((8 * Real.exp 1 ^ 2) ^ d' *
                          ∏ j : Fin d', (Real.log (fanins j.succ.castSucc : ℝ) + 1))) *
                        ((1 / (4 * Real.exp 1)) * (8 * (8 * Real.exp 1 ^ 2)) *
                          (Real.log (mTop : ℝ) + 1) /
                          (16 * Real.exp 1 * (Real.log (mTop : ℝ) + 1))) := by ring
                _ = p * 1 * 1 := by
                      rw [hcancel]
                      congr 1
                      field_simp [ne_of_gt (Real.exp_pos 1), (by linarith : (0 : ℝ) < Real.log (mTop : ℝ) + 1)]
                      ring
                _ = p := by ring
            have hmarg : restrictProb p (fun ρ => t' + 1 ≤ dtDepth (restrictBool F.eval ρ)) =
                chainProb ps (fun δs => t' + 1 ≤ dtDepth (restrictBool F.eval (chainCum δs))) := by
              have hc := chainProb_cum ps (fun ρ => t' + 1 ≤ dtDepth (restrictBool F.eval ρ))
              simpa [hprod_eq] using hc.symm
            have hstar :
                chainProb ps (fun δs => t' + 1 ≤ dtDepth (restrictBool F.eval (chainCum δs))) ≤
                  chainProb ps (fun δs => t' + 1 ≤ (canonTree δs F).starDepth ∧
                    (canonTree δs F).starDepth ≤ n) := by
              refine chainProb_mono h0 h1 (fun δs hle => ?_)
              have hl22 := (rossman19_lemma22_canonDTree δs F).2
              have hval := (rossman19_lemma20_canonTree_valid δs F).2
              have hsupp : (canonTree δs F).starDepth ≤ F.supp.card :=
                canonTree_starDepth_le_supp hval
              have hfn : F.supp.card ≤ n := (Finset.card_le_univ _).trans (by simp)
              exact ⟨hle.trans hl22, hsupp.trans hfn⟩
            have hsplit :
                chainProb ps (fun δs => t' + 1 ≤ (canonTree δs F).starDepth ∧
                    (canonTree δs F).starDepth ≤ n) ≤
                  ∑ u ∈ Finset.Icc (t' + 1) n, ∑ a ∈ boolLists u,
                    chainProb ps (fun δs => ∃ α, (canonTree δs F).follow a = some α) := by
              have hcov : ∀ δs : RestrChain n (d + 1),
                  (t' + 1 ≤ (canonTree δs F).starDepth ∧ (canonTree δs F).starDepth ≤ n) →
                  ∃ u ∈ Finset.Icc (t' + 1) n, ∃ a ∈ boolLists u,
                    ∃ α, (canonTree δs F).follow a = some α := by
                intro δs ⟨hlo, hhi⟩
                obtain ⟨a, ha_len, hsome⟩ :=
                  (canonTree δs F).exists_follow_of_starDepth (canonTree δs F).starDepth rfl
                cases hf : (canonTree δs F).follow a with
                | none => rw [hf] at hsome; simp at hsome
                | some α =>
                    exact ⟨(canonTree δs F).starDepth, Finset.mem_Icc.mpr ⟨hlo, hhi⟩,
                      a, mem_boolLists.mpr ha_len, α, hf⟩
              refine (chainProb_mono h0 h1 hcov).trans ?_
              refine (chainProb_exists_le_sum h0 h1 (Finset.Icc (t' + 1) n) _).trans ?_
              apply Finset.sum_le_sum; intro u _
              exact chainProb_exists_le_sum h0 h1 (boolLists u) _
            have hih := serialSwitchingHyp_midChainPs (n := n) d' fanInit hm_init
            have hinit_ps : Fin.init ps = midChainPs fanInit := by funext i; simp [ps, psPrev]
            rw [← hinit_ps] at hih
            have hterm :
                ∑ u ∈ Finset.Icc (t' + 1) n, ∑ a ∈ boolLists u,
                    chainProb ps (fun δs => ∃ α, (canonTree δs F).follow a = some α) ≤
                  ∑ u ∈ Finset.Icc (t' + 1) n, ((p * lamExact) / 2) ^ u := by
              apply Finset.sum_le_sum; intro u hu
              have hu1 : 1 ≤ u := by have := (Finset.mem_Icc.mp hu).1; omega
              calc
                ∑ a ∈ boolLists u, chainProb ps (fun δs => ∃ α, (canonTree δs F).follow a = some α)
                    ≤ ∑ _a ∈ boolLists u,
                        (4 * Real.exp 1 * ps (Fin.last d) * (Real.log (mTop : ℝ) + 1)) ^ u := by
                      apply Finset.sum_le_sum; intro a ha
                      have ha_len : a.length = u := mem_boolLists.mp ha
                      have h25 := rossman19_prop25_depth_d_switching (n := n) (d := d' + 1)
                        hm_top h0 h1 hih F (le_of_eq hreg.1) hreg.2 a (by omega)
                      simpa [ha_len, mTop] using h25
                _ = (2 : ℝ) ^ u *
                      (4 * Real.exp 1 * pLast * (Real.log (mTop : ℝ) + 1)) ^ u := by
                      rw [Finset.sum_const, card_boolLists, nsmul_eq_mul]; simp [ps]
                _ = ((p * lamExact) / 2) ^ u := by
                      rw [← mul_pow]
                      congr 1
                      dsimp only [pLast]
                      field_simp [ne_of_gt (Real.exp_pos 1),
                        (by linarith : (0 : ℝ) < Real.log (mTop : ℝ) + 1)]
                      ring
            exact (hmarg.trans_le hstar).trans (hsplit.trans (hterm.trans
              (sum_Icc_half_mul_le (by positivity) (le_of_lt hbig) (by omega))))

/-- **Theorem 3 (Rossman 2019, Repaired Constant Criticality of Regular Formulas):**
Every regular depth-`(d + 1)` formula `F : RegFormula n (d + 1)` with fan-in vector
`fanins : Fin (d + 1) → ℕ` (`∀ i, 1 ≤ fanins i`) and size `s = regFaninSize fanins` is
`8 * (8 e²)^d * ((1 / d) ln s + 1)^d`-critical (and `8`-critical when `d = 0`). -/
theorem rossman19_theorem3_regular_formula_criticality {n d : ℕ}
    (fanins : Fin (d + 1) → ℕ) (hm : ∀ i, 1 ≤ fanins i)
    (F : RegFormula n (d + 1)) (hreg : F.IsRegular fanins) :
    IsCritical F.eval (rossmanRegularCriticalityBound d (regFaninSize fanins)) := by
  have hprod := rossman19_theorem3_product_criticality fanins hm F hreg
  cases d with
  | zero =>
      simpa [rossmanProdCriticalityBound, rossmanRegularCriticalityBound] using hprod
  | succ d' =>
      refine IsCritical.mono hprod ?_
      dsimp only [rossmanProdCriticalityBound, rossmanRegularCriticalityBound, regFaninSize]
      have h11 := lemma11_prod_log_add_one (d := d' + 1) (by omega)
        (fun i => fanins i.succ) (fun i => hm i.succ)
      push_cast at h11 ⊢
      exact mul_le_mul_of_nonneg_left h11 (by positivity)

/-- **Quantitative Witness for `Theorem 3` (`8×` Factor & `60^d` Crossover at `d = 140`):**
Certifies:
1. `8 * (8 e²)^d > 60^d` for `d = 139`, whereas `8 * (8 e²)^d < 60^d` for all `d ≥ 140`
   (because `8 e² < 59.1125 < 60`, while `8` is the exact chain-normalization constant);
2. `(1 / (4e)) * (8 * (8 e²) / (16 e)) = 1`, reconciling the `8` factor in `λ = 8 * ∏ (8 e² (ln m + 1))`. -/
theorem rossman19_theorem3_one_eighth_and_crossover_witness :
    (1 / (4 * Real.exp 1)) * ((8 * (8 * Real.exp 1 ^ 2)) / (16 * Real.exp 1)) = 1 ∧
    (8 * Real.exp 1 ^ 2 < 60) ∧
    ((60 : ℝ) ^ 139 < 8 * (8 * Real.exp 1 ^ 2) ^ 139) ∧
    (8 * (8 * Real.exp 1 ^ 2) ^ 140 < (60 : ℝ) ^ 140) := by
  have he_lo : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he_hi : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have h8e2_lo : (591124 : ℝ) / 10000 < 8 * Real.exp 1 ^ 2 := by nlinarith
  have h8e2_hi : 8 * Real.exp 1 ^ 2 < (591125 : ℝ) / 10000 := by nlinarith
  refine ⟨by field_simp [ne_of_gt (Real.exp_pos 1)]; ring, by linarith, ?_, ?_⟩
  · have hpow := pow_lt_pow_left₀ h8e2_lo (by norm_num) (by norm_num : 139 ≠ 0)
    have hnum : (60 : ℝ) ^ 139 < 8 * ((591124 : ℝ) / 10000) ^ 139 := by norm_num
    linarith
  · have hpow := pow_lt_pow_left₀ h8e2_hi (by positivity) (by norm_num : 140 ≠ 0)
    have hnum : 8 * ((591125 : ℝ) / 10000) ^ 140 < (60 : ℝ) ^ 140 := by norm_num
    linarith

/-- Depth-lift one layer of a regular formula by wrapping it in an `s`-ary `OR` gate repeating `F`. -/
private def liftRegStep {n : ℕ} (s : ℕ) {k : ℕ} (F : RegFormula n k) : RegFormula n (k + 1) :=
  RegFormula.gate true (List.replicate s F)

private theorem liftRegStep_eval {n s : ℕ} (hs : 1 ≤ s) {k : ℕ} (F : RegFormula n k)
    (x : Fin n → Bool) : (liftRegStep s F).eval x = F.eval x := by
  simp only [liftRegStep, RegFormula.eval, List.any_replicate]
  cases F.eval x <;> simp [Nat.ne_of_gt hs]

private theorem liftRegStep_isRegular {n s : ℕ} {k : ℕ} {F : RegFormula n k}
    (h : F.IsRegular (fun _ => s)) : (liftRegStep s F).IsRegular (fun _ => s) :=
  ⟨List.length_replicate, fun _ hc => (List.mem_replicate.mp hc).2 ▸ h⟩

/-- Depth-`k` regular formula constantly evaluating to Boolean `b` with uniform fan-in `s`. -/
private def constReg {n : ℕ} (s : ℕ) (b : Bool) : (k : ℕ) → RegFormula n k
  | 0 => .const b
  | k + 1 => liftRegStep s (constReg s b k)

private theorem constReg_eval {n s : ℕ} (hs : 1 ≤ s) (b : Bool) :
    ∀ (k : ℕ) (x : Fin n → Bool), (constReg (n := n) s b k).eval x = b
  | 0, _ => rfl
  | k + 1, x => (liftRegStep_eval hs (constReg s b k) x).trans (constReg_eval hs b k x)

private theorem constReg_isRegular {n s : ℕ} (b : Bool) :
    ∀ k : ℕ, (constReg (n := n) s b k).IsRegular (fun _ => s)
  | 0 => trivial
  | k + 1 => liftRegStep_isRegular (constReg_isRegular b k)

/-- Pad-and-lift a regular formula from depth `k` to `t` (`k ≤ t`). -/
private def liftRegTo {n : ℕ} (s : ℕ) : ∀ (k t : ℕ), k ≤ t → RegFormula n k → RegFormula n t
  | k, 0, hk, F => (Nat.eq_zero_of_le_zero hk).symm ▸ F
  | k, t + 1, hk, F =>
      if h : k = t + 1 then h ▸ F else liftRegStep s (liftRegTo s k t (by omega) F)

private theorem liftRegTo_eval {n s : ℕ} (hs : 1 ≤ s) :
    ∀ (k t : ℕ) (hk : k ≤ t) (F : RegFormula n k) (x : Fin n → Bool),
      (liftRegTo s k t hk F).eval x = F.eval x
  | k, 0, hk, F, _ => by obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk; rfl
  | k, t + 1, hk, F, x => by
      dsimp only [liftRegTo]
      split_ifs with h
      · subst h; rfl
      · rw [liftRegStep_eval hs]; exact liftRegTo_eval hs k t (by omega) F x

private theorem liftRegTo_isRegular {n s : ℕ} :
    ∀ (k t : ℕ) (hk : k ≤ t) (F : RegFormula n k),
      F.IsRegular (fun _ => s) → (liftRegTo s k t hk F).IsRegular (fun _ => s)
  | k, 0, hk, F, hF => by obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk; exact hF
  | k, t + 1, hk, F, hF => by
      dsimp only [liftRegTo]
      split_ifs with h
      · subst h; exact hF
      · exact liftRegStep_isRegular (liftRegTo_isRegular k t (by omega) F hF)

/-- Construct a uniform fan-in `s` gate of polarity `isOr` from `cs` (`cs.length ≤ s`) by repeating
the head child (or `constReg s (!isOr) k` if `cs = []`). -/
private def gatePad {n : ℕ} (s : ℕ) (isOr : Bool) {k : ℕ} (cs : List (RegFormula n k)) :
    RegFormula n (k + 1) :=
  let filler := match cs with | c0 :: _ => c0 | [] => constReg s (!isOr) k
  RegFormula.gate isOr (cs ++ List.replicate (s - cs.length) filler)

private theorem gatePad_isRegular {n s : ℕ} (isOr : Bool) {k : ℕ}
    (cs : List (RegFormula n k)) (hlen : cs.length ≤ s)
    (hcs : ∀ c ∈ cs, c.IsRegular (fun _ => s)) :
    (gatePad s isOr cs).IsRegular (fun _ => s) := by
  refine ⟨by dsimp only [gatePad]; simp; omega, fun c hc => ?_⟩
  simp only [List.mem_append, List.mem_replicate] at hc
  rcases hc with hmem | ⟨_, rfl⟩
  · exact hcs c hmem
  · cases cs with
    | nil => exact constReg_isRegular (!isOr) k
    | cons c0 _ => exact hcs c0 List.mem_cons_self

private theorem gatePad_eval {n s : ℕ} (hs : 1 ≤ s) (isOr : Bool) {k : ℕ}
    (cs : List (RegFormula n k)) (x : Fin n → Bool) :
    (gatePad s isOr cs).eval x =
      (if isOr then cs.any (fun c => c.eval x) else cs.all (fun c => c.eval x)) := by
  cases cs with
  | nil =>
      cases isOr <;> simp [gatePad, RegFormula.eval, List.all_replicate, List.any_replicate,
        constReg_eval hs, Nat.ne_of_gt hs]
  | cons c0 crest =>
      cases isOr
      · simp only [gatePad, Bool.false_eq_true, ↓reduceIte, RegFormula.eval, List.all_append,
          List.all_replicate, List.all_cons]
        cases c0.eval x <;> simp
      · simp only [gatePad, ↓reduceIte, RegFormula.eval, List.any_append,
          List.any_replicate, List.any_cons]
        cases c0.eval x <;> simp

private theorem init_le_foldl_max {α : Type*} (l : List α) (f : α → ℕ) (init : ℕ) :
    init ≤ l.foldl (fun m i => max m (f i)) init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons _ _ ih => exact (le_max_left _ _).trans (ih _)

private theorem mem_le_foldl_max {α : Type*} {l : List α} {f : α → ℕ} {init : ℕ} {x : α}
    (hx : x ∈ l) : f x ≤ l.foldl (fun m i => max m (f i)) init := by
  induction l generalizing init with
  | nil => cases hx
  | cons a t ih =>
      simp only [List.foldl_cons, List.mem_cons] at hx ⊢
      rcases hx with rfl | ht
      · exact (le_max_right _ _).trans (init_le_foldl_max t f _)
      · exact ih ht

/-- Depth-tagged regular formula wire used during topological `DeMorganAC0` compilation. -/
private structure RegWire (n : ℕ) where
  dep : ℕ
  formula : RegFormula n dep

private def compileChildren {n : ℕ} (s : ℕ) (acc : List (RegWire n)) (cs : List ℕ)
    (maxDep : ℕ) : List (RegFormula n maxDep) :=
  ((List.range acc.length).filter (fun i => decide (i ∈ cs))).map (fun i =>
    let w := acc.getD i ⟨0, .const false⟩
    if h : w.dep ≤ maxDep then liftRegTo s w.dep maxDep h w.formula else constReg s false maxDep)

private def compileGateStep {n : ℕ} (s : ℕ) (acc : List (RegWire n)) :
    DMGate n → RegWire n
  | .lit l => ⟨0, .lit l⟩
  | .const b => ⟨0, .const b⟩
  | .andGate cs =>
      let maxDep := cs.foldl (fun m i => max m (acc.getD i ⟨0, .const false⟩).dep) 0
      ⟨maxDep + 1, gatePad s false (compileChildren s acc cs maxDep)⟩
  | .orGate cs =>
      let maxDep := cs.foldl (fun m i => max m (acc.getD i ⟨0, .const false⟩).dep) 0
      ⟨maxDep + 1, gatePad s true (compileChildren s acc cs maxDep)⟩

private def dmCompileWires {n : ℕ} (s : ℕ) (gs : List (DMGate n)) : List (RegWire n) :=
  gs.foldl (fun acc g => acc ++ [compileGateStep s acc g]) []

private theorem compileGateStep_spec {n s : ℕ} (hs : 1 ≤ s) (acc : List (RegWire n))
    (hlen : acc.length ≤ s) (hreg : ∀ w ∈ acc, w.formula.IsRegular (fun _ => s))
    (g : DMGate n) (hg : g.valid acc.length = true) :
    (compileGateStep s acc g).dep = dmGateDepth (acc.map (·.dep)) g ∧
    (compileGateStep s acc g).formula.IsRegular (fun _ => s) ∧
    (∀ x : Fin n → Bool, (compileGateStep s acc g).formula.eval x =
      g.eval x (acc.map (fun w => w.formula.eval x))) := by
  have hdep_eq : ∀ i : ℕ, (acc.getD i ⟨0, .const false⟩).dep = (acc.map (·.dep)).getD i 0 := by
    intro i; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases acc[i]? <;> rfl
  have heval_eq : ∀ (x : Fin n → Bool) (i : ℕ),
      (acc.getD i ⟨0, .const false⟩).formula.eval x =
        (acc.map (fun w => w.formula.eval x)).getD i false := by
    intro x i
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases acc[i]? <;> rfl
  have hmax_eq : ∀ cs : List ℕ,
      cs.foldl (fun m i => max m (acc.getD i ⟨0, .const false⟩).dep) 0 =
        cs.foldl (fun m i => max m ((acc.map (·.dep)).getD i 0)) 0 := by
    intro cs
    have hgen : ∀ init : ℕ,
        cs.foldl (fun m i => max m (acc.getD i ⟨0, .const false⟩).dep) init =
          cs.foldl (fun m i => max m ((acc.map (·.dep)).getD i 0)) init := by
      induction cs with
      | nil => intro _; rfl
      | cons a t ih => intro init; simp only [List.foldl_cons, hdep_eq a]; exact ih _
    exact hgen 0
  have hfilt_reg : ∀ cs maxDep, (compileChildren s acc cs maxDep).length ≤ s ∧
      (∀ c ∈ compileChildren s acc cs maxDep, c.IsRegular (fun _ => s)) := by
    intro cs maxDep
    refine ⟨?_, fun c hc => ?_⟩
    · simp only [compileChildren, List.length_map]
      exact (List.length_filter_le _ _).trans (by simp [hlen])
    · simp only [compileChildren, List.mem_map, List.mem_filter, List.mem_range] at hc
      rcases hc with ⟨i, ⟨hi, _⟩, rfl⟩
      split_ifs with hle
      · refine liftRegTo_isRegular _ _ hle _ ?_
        have hget : acc.getD i ⟨0, .const false⟩ = acc[i]'hi := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
        rw [hget]; exact hreg _ (List.getElem_mem hi)
      · exact constReg_isRegular false maxDep
  have hfilt_mem : ∀ cs : List ℕ, cs.all (fun i => decide (i < acc.length)) = true →
      ∀ i : ℕ, i ∈ (List.range acc.length).filter (fun i => decide (i ∈ cs)) ↔ i ∈ cs := by
    intro cs hval i
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, and_iff_right_iff_imp]
    intro hi; exact of_decide_eq_true (List.all_eq_true.mp hval i hi)
  cases g with
  | lit l => exact ⟨rfl, trivial, fun _ => rfl⟩
  | const b => exact ⟨rfl, trivial, fun _ => rfl⟩
  | andGate cs =>
      let maxDep := cs.foldl (fun m i => max m (acc.getD i ⟨0, .const false⟩).dep) 0
      have hmax_le : ∀ i ∈ cs, (acc.getD i ⟨0, .const false⟩).dep ≤ maxDep := fun i hi => by
        dsimp only [maxDep]
        exact mem_le_foldl_max (f := fun j => (acc.getD j ⟨0, .const false⟩).dep) hi
      refine ⟨by dsimp only [compileGateStep, dmGateDepth]; rw [hmax_eq, Nat.add_comm],
        gatePad_isRegular false _ (hfilt_reg cs maxDep).1 (hfilt_reg cs maxDep).2, fun x => ?_⟩
      rw [compileGateStep, gatePad_eval hs false]
      simp only [Bool.false_eq_true, ↓reduceIte, DMGate.eval, compileChildren]
      rw [Bool.eq_iff_iff, List.all_map, List.all_eq_true, List.all_eq_true]
      simp only [Function.comp_apply]
      have hm := hfilt_mem cs (by simpa [DMGate.valid] using hg)
      constructor
      · intro h i hi
        have h1 := h i ((hm i).mpr hi)
        have hle := hmax_le i hi
        split_ifs at h1 with hle'
        · rw [liftRegTo_eval hs] at h1; rwa [← heval_eq]
        · exact absurd hle hle'
      · intro h i hi
        have hi' := (hm i).mp hi
        have hle := hmax_le i hi'
        split_ifs with hle'
        · rw [liftRegTo_eval hs, heval_eq]; exact h i hi'
        · exact absurd hle hle'
  | orGate cs =>
      let maxDep := cs.foldl (fun m i => max m (acc.getD i ⟨0, .const false⟩).dep) 0
      have hmax_le : ∀ i ∈ cs, (acc.getD i ⟨0, .const false⟩).dep ≤ maxDep := fun i hi => by
        dsimp only [maxDep]
        exact mem_le_foldl_max (f := fun j => (acc.getD j ⟨0, .const false⟩).dep) hi
      refine ⟨by dsimp only [compileGateStep, dmGateDepth]; rw [hmax_eq, Nat.add_comm],
        gatePad_isRegular true _ (hfilt_reg cs maxDep).1 (hfilt_reg cs maxDep).2, fun x => ?_⟩
      rw [compileGateStep, gatePad_eval hs true]
      simp only [↓reduceIte, DMGate.eval, compileChildren]
      rw [Bool.eq_iff_iff, List.any_map, List.any_eq_true, List.any_eq_true]
      simp only [Function.comp_apply]
      have hm := hfilt_mem cs (by simpa [DMGate.valid] using hg)
      constructor
      · rintro ⟨i, hi, h1⟩
        have hi' := (hm i).mp hi
        have hle := hmax_le i hi'
        split_ifs at h1 with hle'
        · rw [liftRegTo_eval hs, heval_eq] at h1; exact ⟨i, hi', h1⟩
        · exact absurd hle hle'
      · rintro ⟨i, hi', h1⟩
        have hi := (hm i).mpr hi'
        have hle := hmax_le i hi'
        refine ⟨i, hi, ?_⟩
        split_ifs with hle'
        · rw [liftRegTo_eval hs, heval_eq]; exact h1
        · exact absurd hle hle'

private theorem dmCompile_foldl_inv {n s : ℕ} (hs : 1 ≤ s) :
    ∀ (gs : List (DMGate n)) (acc₀ : List (RegWire n)),
      acc₀.length + gs.length ≤ s →
      (∀ i (hi : i < gs.length), (gs[i]'hi).valid (acc₀.length + i) = true) →
      (∀ w ∈ acc₀, w.formula.IsRegular (fun _ => s)) →
      let accF := gs.foldl (fun acc g => acc ++ [compileGateStep s acc g]) acc₀
      accF.length = acc₀.length + gs.length ∧
      accF.map (·.dep) = gs.foldl (fun ds g => ds ++ [dmGateDepth ds g]) (acc₀.map (·.dep)) ∧
      (∀ x : Fin n → Bool,
        accF.map (fun w => w.formula.eval x) = dmEvalGates x gs (acc₀.map (fun w => w.formula.eval x))) ∧
      (∀ w ∈ accF, w.formula.IsRegular (fun _ => s))
  | [], acc₀, _, _, hreg₀ => ⟨rfl, rfl, fun _ => rfl, hreg₀⟩
  | g :: rest, acc₀, hlen, hval, hreg₀ => by
      have hg : g.valid acc₀.length = true := hval 0 (by simp)
      obtain ⟨hdep_g, hreg_g, heval_g⟩ :=
        compileGateStep_spec hs acc₀ (by simp at hlen; omega) hreg₀ g hg
      let acc₁ := acc₀ ++ [compileGateStep s acc₀ g]
      have hlen₁ : acc₁.length + rest.length ≤ s := by simp [acc₁]; simp at hlen; omega
      have hval₁ : ∀ i (hi : i < rest.length), (rest[i]'hi).valid (acc₁.length + i) = true := by
        intro i hi
        have h := hval (i + 1) (by simp; omega)
        simp only [acc₁, List.length_append, List.length_singleton, List.getElem_cons_succ] at h ⊢
        rwa [Nat.add_right_comm]
      have hreg₁ : ∀ w ∈ acc₁, w.formula.IsRegular (fun _ => s) := by
        intro w hw; simp only [acc₁, List.mem_append, List.mem_singleton] at hw
        rcases hw with hw₀ | rfl
        · exact hreg₀ w hw₀
        · exact hreg_g
      obtain ⟨hl, hd, he, hr⟩ := dmCompile_foldl_inv hs rest acc₁ hlen₁ hval₁ hreg₁
      refine ⟨by rw [List.foldl_cons, hl]; simp [acc₁]; omega,
        by simpa only [List.foldl_cons, acc₁, List.map_append, List.map_singleton, hdep_g] using hd,
        fun x => by
          simpa only [dmEvalGates, List.foldl_cons, acc₁, List.map_append, List.map_singleton,
            heval_g x] using he x, hr⟩

/-- **Compile Any Well-Formed `DeMorganAC0` Circuit into a Uniform Regular Formula (`RegFormula`):**
A well-formed depth-`≤ d + 1`, size-`s` (`C.gates.length`) `DeMorganAC0 n` circuit compiles to an
equivalent regular formula `F : RegFormula n (d + 1)` of uniform fan-in `s` at every layer. -/
def deMorganAC0ToRegFormula {n d : ℕ} (C : DeMorganAC0 n) : RegFormula n (d + 1) :=
  let s := C.gates.length
  let wires := dmCompileWires s C.gates
  let w := wires.getD C.output ⟨0, .const false⟩
  if h : w.dep ≤ d + 1 then liftRegTo s w.dep (d + 1) h w.formula else constReg s false (d + 1)

/-- Correctness and regularity of `deMorganAC0ToRegFormula`. -/
theorem deMorganAC0ToRegFormula_spec {n d : ℕ} (C : DeMorganAC0 n) (hwf : C.WellFormed)
    (hdep : C.depth ≤ d + 1) :
    (deMorganAC0ToRegFormula (d := d) C).IsRegular (fun _ => C.gates.length) ∧
    (∀ x : Fin n → Bool, (deMorganAC0ToRegFormula (d := d) C).eval x = C.eval x) := by
  have hs : 1 ≤ C.gates.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hwf.1
  have hval : ∀ i (hi : i < C.gates.length), (C.gates[i]'hi).valid (0 + i) = true := by
    intro i hi; simpa using hwf.2 ⟨i, hi⟩
  obtain ⟨hlen, hdeps, hevals, hregs⟩ :=
    dmCompile_foldl_inv hs C.gates [] (by simp) hval (fun _ h => by cases h)
  change (dmCompileWires C.gates.length C.gates).length = 0 + C.gates.length at hlen
  change (dmCompileWires C.gates.length C.gates).map (·.dep) = dmDepths C.gates at hdeps
  change ∀ x, (dmCompileWires C.gates.length C.gates).map (fun w => w.formula.eval x) =
      dmEvalGates x C.gates [] at hevals
  let wires := dmCompileWires C.gates.length C.gates
  have hout : C.output < wires.length := by rw [hlen, zero_add]; exact hwf.1
  let w := wires.getD C.output ⟨0, .const false⟩
  have hw_eq : w = wires[C.output]'hout := by
    simp [w, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hout]
  have hw_dep : w.dep ≤ d + 1 := by
    have hmem : w.dep ∈ dmDepths C.gates := by
      rw [← hdeps, hw_eq]; exact List.mem_map.mpr ⟨wires[C.output]'hout, List.getElem_mem hout, rfl⟩
    exact (mem_le_foldl_max (f := id) hmem).trans hdep
  have hw_reg : w.formula.IsRegular (fun _ => C.gates.length) := by
    rw [hw_eq]; exact hregs _ (List.getElem_mem hout)
  refine ⟨?_, fun x => ?_⟩
  · dsimp only [deMorganAC0ToRegFormula]
    split_ifs with h
    · exact liftRegTo_isRegular _ _ h _ hw_reg
    · exact absurd hw_dep h
  · dsimp only [deMorganAC0ToRegFormula]
    split_ifs with h
    · rw [liftRegTo_eval hs]
      change w.formula.eval x = C.eval x
      rw [hw_eq]
      have h1 : (wires.map (fun w => w.formula.eval x)).getD C.output false = C.eval x := by
        rw [hevals x]; rfl
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hout] at h1
      simpa using h1
    · exact absurd hw_dep h

/-- **Section 1.2 General `AC⁰` Circuit Criticality Bound (Rossman 2019, Theorem 3 Corollary):**
Every well-formed `DeMorganAC0 n` circuit of depth `≤ d + 1` and gate count `C.gates.length ≤ s`
(`1 ≤ s`) is `(8 * (8 e²)^d * (ln s + 1)^d)`-critical. -/
theorem deMorganAC0_criticality_bound {n d s : ℕ} (_hs : 1 ≤ s) (C : DeMorganAC0 n)
    (hwf : C.WellFormed) (hdep : C.depth ≤ d + 1) (hsz : C.gates.length ≤ s) :
    IsCritical C.eval (8 * (8 * Real.exp 1 ^ 2) ^ d * (Real.log (s : ℝ) + 1) ^ d) := by
  have hsC : 1 ≤ C.gates.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hwf.1
  obtain ⟨hreg, heval⟩ := deMorganAC0ToRegFormula_spec C hwf hdep
  have hprod := rossman19_theorem3_product_criticality (fun _ => C.gates.length) (fun _ => hsC)
    (deMorganAC0ToRegFormula C) hreg
  have hfeq : C.eval = (deMorganAC0ToRegFormula (d := d) C).eval := funext (fun x => (heval x).symm)
  rw [hfeq]
  refine IsCritical.mono hprod ?_
  have hprod_le : (∏ _i : Fin d, (Real.log (C.gates.length : ℝ) + 1)) ≤
      (Real.log (s : ℝ) + 1) ^ d := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    refine pow_le_pow_left₀ (by
      have := Real.log_nonneg (by exact_mod_cast hsC : (1 : ℝ) ≤ C.gates.length); linarith) ?_ d
    have hlog := Real.log_le_log (by exact_mod_cast hsC : (0 : ℝ) < C.gates.length)
      (by exact_mod_cast hsz : (C.gates.length : ℝ) ≤ s)
    linarith
  exact mul_le_mul_of_nonneg_left hprod_le (by positivity)

/-- **Section 9 Counterexample (Rossman 2019, Non-Monotonicity of Canonical Tree Size):**
For every `m ≥ 2`, the regular depth-2 formula `sec9Formula m` of fan-in `![m + 2, 2 ^ m + 1]`
satisfies `|T(F_m)| = 2 ^ m + 3 < 2 ^ (m + 1) = |T(F_m ↾ {x₀ ↦ false})|` (with concrete
`7 < 8` witness at `m = 2`), refuting the omitted monotonicity claim in Section 9. -/
theorem rossman19_sec9_monotonicity_refutation :
    ((canonTree (constChain2 (emptyRestr : Restriction 4)) (sec9Formula 2)).branchCount = 7 ∧
     (canonTree (constChain2 (emptyRestr : Restriction 4))
       ((sec9Formula 2).restrict (singleRestr 0 false))).branchCount = 8 ∧ 7 < 8) ∧
    ∀ m : ℕ, 2 ≤ m →
      (sec9Formula m).IsRegular ![m + 2, 2 ^ m + 1] ∧
      (canonTree (constChain2 (emptyRestr : Restriction (m + 2))) (sec9Formula m)).branchCount = 2 ^ m + 3 ∧
      (canonTree (constChain2 (emptyRestr : Restriction (m + 2)))
        ((sec9Formula m).restrict (singleRestr 0 false))).branchCount = 2 ^ (m + 1) ∧
      (canonTree (constChain2 (emptyRestr : Restriction (m + 2))) (sec9Formula m)).branchCount <
        (canonTree (constChain2 (emptyRestr : Restriction (m + 2)))
          ((sec9Formula m).restrict (singleRestr 0 false))).branchCount := by
  refine ⟨⟨by simpa using sec9_canonTree_branchCount 2,
      by simpa using sec9_restricted_canonTree_branchCount 2, by omega⟩, fun m hm => ?_⟩
  have hc1 := sec9_canonTree_branchCount m
  have hc2 := sec9_restricted_canonTree_branchCount m
  have hpow : 4 ≤ 2 ^ m := by
    have : (2 : ℕ) ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    simpa using this
  refine ⟨sec9Formula_isRegular m, hc1, hc2, ?_⟩
  rw [hc1, hc2, pow_succ']
  omega

end PNP.Rossman19RegularFormulaCriticalityTheorem



