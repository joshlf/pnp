/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FMP82FullBasisFormulaCore
import PNP.Goldberg15WireGridCore
import PNP.GHM19GridBicliqueCore
import PNP.GHM19BoundaryStaircasesCore
import PNP.GHM19GridBicliqueTheorem

/-!
# Guo–Huynh–Macchia (2019) Grid Biclique Covering Atlas & Cross-Domain Bridges

This master atlas completes the formalization of Krystal Guo, Tony Huynh, and Marco Macchia,
*The Biclique Covering Number of Grids*, *Electron. J. Combin.* 26(4):P4.27 (2019),
`doi:10.37236/8316`, `arXiv:1811.03396v3`:

1. **Claim 11, Lemma 6, & Theorem 1 (`Section 1`):**
   - Double-staircase width decomposition (`claim11_arithmetic_decomposition`), necessity on even
     grids (`lemma6_necessary_even_grid`), computable closed-form `ghm19BicliqueNum`, exact theorem
     `theorem1_exact_bc`, transpose-symmetric `theorem1_all_dims`, and Frobenius threshold
     `theorem1_frobenius_threshold`.
2. **Boolean Bipartite Adjacency 1-Rectangle Equivalence (`Section 2`):**
   - Formalizes monochromatic `1`-rectangles `BiadjRect` over the reduced bipartite adjacency
     matrix `gridBiadj p q` and proves `adjRectCover_iff_bicliqueCover`.
3. **Discrete `2^k` Boolean-Rank / Row-Signature Lower Bound (`Section 3`):**
   - Proves purely inductively in `Nat` (`distinct_boolLists_length_le_pow2`,
     `biadj_distinct_rows_pow2_bound`) that every biclique cover of size `k` for `2 ≤ p`, `3 ≤ q`
     satisfies `(p * q) / 2 ≤ (allEvenGridVerts p q).length ≤ 2 ^ k`.
4. **Cross-Domain Bridges (`Section 4`):**
   - `goldberg15_wire_grid_biclique_bridge`: connects `Goldberg15WireGridCore` (`Dir.stepSq`,
     `IsBrouwerSol`) with `GridEdge`/`MaxBiclique.c4` coverage in $G_{p,q}$ and $G_{N,N}$.
   - `fmp82_formula_biclique_sum_bridge`: connects `FMP82FullBasisFormulaCore` (`listSum`,
     `orB2Form`, `parity_exact_b2_size`) with total covered grid incidences (`2*p*q - p - q ≤ 4*C.length`).
5. **Small-Grid `decide` Witnesses & Negative Controls (`Section 5`):**
   - Finite kernel verification of exact covering numbers on $G_{1,4}, G_{2,5}, G_{3,3}, G_{4,4}, G_{4,5}$,
     explicit 7-biclique witness on $G_{4,4}$, and negative controls `NC-GHM-1` (`G_{4,6}`) & `NC-GHM-2` (`G_{4,11}`).
6. **Master Attestation Package (`Section 6`):**
   - Packages the full Guo–Huynh–Macchia (2019) formalization in `GuoHuynhMacchia19Package`.
-/

set_option autoImplicit false

namespace PNP.GuoHuynhMacchia19GridBicliqueAtlas

open PNP.FMP82FullBasisFormulaCore
open PNP.Goldberg15WireGridCore
open PNP.GHM19GridBicliqueCore
open PNP.GHM19BoundaryStaircasesCore
open PNP.GHM19GridBicliqueTheorem

/-! ## Section 1: Claim 11, Lemma 6, & Theorem 1 -/

-- Sums over duplicate-free lists with identical membership are equal.
private theorem listSum_eq_of_nodup_iff {α : Type} {l₁ l₂ : List α} (f : α → Nat)
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (hiff : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : listSum l₁ f = listSum l₂ f := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons y _ => exact False.elim (List.not_mem_nil ((hiff y).mpr List.mem_cons_self))
  | cons a t ih =>
    have hnd := List.nodup_cons.mp h1
    obtain ⟨A, B, rfl⟩ := List.append_of_mem ((hiff a).mp List.mem_cons_self)
    rcases List.nodup_append.mp h2 with ⟨hA, hB, hdisj⟩; have hB' := List.nodup_cons.mp hB
    have hAB_nd : (A ++ B).Nodup := List.nodup_append.mpr
      ⟨hA, hB'.2, fun x hx y hy => hdisj x hx y (List.mem_cons_of_mem a hy)⟩
    have ha_not : a ∉ A ++ B := fun hm =>
      (List.mem_append.mp hm).elim (fun m => hdisj a m a List.mem_cons_self rfl) hB'.1
    have hsub := ih hnd.2 hAB_nd fun x => ⟨fun hx => by
      rcases List.mem_append.mp ((hiff x).mp (List.mem_cons_of_mem _ hx)) with m | m
      · exact List.mem_append_left _ m
      · rcases List.mem_cons.mp m with rfl | m'; exact False.elim (hnd.1 hx); exact List.mem_append_right _ m',
      fun hx => by
        have hm := (hiff x).mpr (Or.elim (List.mem_append.mp hx)
          (fun m => List.mem_append_left (a :: B) m)
          (fun m => List.mem_append_right A (List.mem_cons_of_mem _ m)))
        rcases List.mem_cons.mp hm with rfl | ht; exact False.elim (ha_not hx); exact ht⟩
    simp only [listSum_cons, listSum_append] at hsub ⊢; omega

-- `listSum` of a constant equals `l.length * c`.
private theorem listSum_const {α : Type} (l : List α) (c : Nat) :
    listSum l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp [listSum]
  | cons _ _ ih => simp [listSum_cons, ih, Nat.succ_mul]; omega

-- Bijection invariance of `listSum` on duplicate-free lists.
private theorem listSum_bij {α β : Type} {l₁ : List α} {l₂ : List β} (f₁ : α → Nat) (f₂ : β → Nat)
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (φ : α → β)
    (hmap : ∀ a ∈ l₁, φ a ∈ l₂ ∧ f₁ a = f₂ (φ a))
    (hinj : ∀ a₁ ∈ l₁, ∀ a₂ ∈ l₁, φ a₁ = φ a₂ → a₁ = a₂)
    (hsurj : ∀ b ∈ l₂, ∃ a ∈ l₁, φ a = b) : listSum l₁ f₁ = listSum l₂ f₂ := by
  have hL : listSum l₁ f₁ = listSum (l₁.map φ) f₂ := by
    clear h1 h2 hinj hsurj
    induction l₁ with
    | nil => rfl
    | cons a t ih =>
      simp only [List.map_cons, listSum_cons, (hmap a List.mem_cons_self).2,
        ih (fun x hx => hmap x (List.mem_cons_of_mem a hx))]
  rw [hL]; apply listSum_eq_of_nodup_iff f₂ (nodup_map_of_injOn l₁ φ h1 hinj) h2
  intro b; constructor
  · intro hb; rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩; exact (hmap a ha).1
  · intro hb; obtain ⟨a, ha, rfl⟩ := hsurj b hb; exact List.mem_map.mpr ⟨a, ha, rfl⟩

-- Cones inject extra-multiplicity vertical edges onto internal boundary gaps.
private theorem cone_bij_sum {nsV : List GridEdge} (hnd : nsV.Nodup)
    {gs : List (Nat × Nat)} (hg_nd : gs.Nodup) (hpw : gs.Pairwise (fun a b => a.2 ≤ b.1))
    (cone : Nat × Nat → GridEdge → Bool)
    (hdisj : ∀ {a b : Nat × Nat} {e : GridEdge}, a.2 ≤ b.1 → cone a e = true → cone b e = true → False)
    (hex : ∀ e ∈ nsV, ∃ g ∈ gs, cone g e = true)
    (huniq : ∀ g ∈ gs, ∀ e₁ ∈ nsV, ∀ e₂ ∈ nsV, cone g e₁ = true → cone g e₂ = true → e₁ = e₂) :
    let findG (e : GridEdge) : Nat × Nat := (gs.find? (fun g => cone g e)).getD (0, 0)
    let Gc := gs.filter (fun g => nsV.any (fun e => cone g e))
    (∀ e ∈ nsV, findG e ∈ Gc ∧ cone (findG e) e = true) ∧
    (∀ fG fE, (∀ e ∈ nsV, fE e = fG (findG e)) → listSum Gc fG = listSum nsV fE) := by
  intro findG Gc
  have hmem : ∀ e ∈ nsV, findG e ∈ Gc ∧ cone (findG e) e = true := fun e he => by
    obtain ⟨g0, hg0, hc0⟩ := hex e he
    have hne : gs.find? (fun g => cone g e) ≠ none :=
      fun hn => absurd hc0 (List.find?_eq_none.mp hn g0 hg0)
    cases hf : gs.find? (fun g => cone g e) with
    | none => exact False.elim (hne hf)
    | some g =>
      have hg := List.mem_of_find?_eq_some hf
      have hc : cone g e = true := List.find?_some (p := fun g => cone g e) hf
      have hfg : findG e = g := by simp [findG, hf]
      rw [hfg]; exact ⟨List.mem_filter.mpr ⟨hg, List.any_eq_true.mpr ⟨e, he, hc⟩⟩, hc⟩
  refine ⟨hmem, fun fG fE hfe => ?_⟩
  dsimp only [Gc]
  exact (listSum_bij fE fG hnd (nodup_filter_list _ hg_nd) findG
    (fun e he => ⟨(hmem e he).1, hfe e he⟩)
    (fun e₁ he1 e₂ he2 heq => huniq (findG e₁) (List.mem_filter.mp (hmem e₁ he1).1).1 e₁ he1 e₂ he2
      (hmem e₁ he1).2 (heq ▸ (hmem e₂ he2).2))
    (fun g hg => by
      simp only [List.mem_filter, List.any_eq_true] at hg
      obtain ⟨e, he, hc⟩ := hg.2; refine ⟨e, he, ?_⟩; apply Classical.byContradiction; intro hne
      rcases pairwise_rel_of_ne hpw (List.mem_filter.mp (hmem e he).1).1 hg.1 hne with h | h
      · exact hdisj h (hmem e he).2 hc
      · exact hdisj h hc (hmem e he).2)).symm

-- Non-cone `2(p - 2)`-wide bottom gaps biject with adjacent `TT` pairs on `topSideBits`.
private theorem botTT_bij_topTT {p q : Nat} (hp : 4 ≤ p) (hq : p ≤ q) (hpe : p % 2 = 0)
    {C : List MaxBiclique} (hC : IsProperMaxCover p q C) (hlen : C.length = p * q / 2 - 1)
    (hL5 : Lemma5Props p q C) (hc10 : Claim10Props p q C) :
    let nsV := (nonSpecialEdges p q).filter (fun e => !e.isHoriz && decide (1 ≤ extraMult p q C e))
    let B_TT := (internalGaps (botSideBits p q C)).filter (fun g => !nsV.any (fun e => inBotGapCone g.1 g.2 e))
    B_TT.length = countTT (topSideBits p q C) ∧ gapWidthSum B_TT = B_TT.length * (2 * (p - 2)) := by
  intro nsV B_TT
  have hB_hw : ∀ g ∈ B_TT, g ∈ internalGaps (botSideBits p q C) ∧ g.2 - g.1 - 1 = 2 * (p - 2) ∧
      MaxBiclique.c4 (g.1 + p - 2) (p - 2) ∈ C ∧ MaxBiclique.c4 (g.1 + p - 1) (p - 2) ∈ C := fun g hg => by
    simp only [B_TT, List.mem_filter, Bool.not_eq_true'] at hg
    rcases botSideBits_gap_witness hp hq hpe hC hlen hL5 hg.1 with ⟨e, he_ns, hcone, hhor, hex⟩ | hw
    · exfalso; have ha : nsV.any (fun e => inBotGapCone g.1 g.2 e) = true :=
        List.any_eq_true.mpr ⟨e, List.mem_filter.mpr ⟨he_ns, by simp [hhor, hex]⟩, hcone⟩
      rw [ha] at hg; cases hg.2
    · exact ⟨hg.1, hw⟩
  have hT_len : (topSideBits p q C).length = q - 1 := by simp [topSideBits, bdySlice]
  let topTT := (List.range (q - 2)).filter (adjTT (topSideBits p q C))
  have hcount : countTT (topSideBits p q C) = topTT.length := by
    rw [countTT_eq_filter_length, hT_len, show q - 1 - 1 = q - 2 by omega]
  have heq_len : B_TT.length = topTT.length := by
    have h1 := listSum_bij (l₁ := B_TT) (l₂ := topTT) (fun _ => 1) (fun _ => 1)
      (nodup_filter_list _ (internalGaps_nodup _))
      (nodup_filter_list (adjTT (topSideBits p q C)) List.nodup_range)
      (fun g => q - 2 - (g.1 + p - 1))
      (fun g hg => by
        obtain ⟨hg_in, hw, hc1, hc2⟩ := hB_hw g hg
        have hg2 := (internalGaps_spec hg_in).2.1; simp [botSideBits, bdySlice] at hg2
        have hlt : q - 2 - (g.1 + p - 1) < q - 2 := by omega
        have hi1 : q - 2 - (g.1 + p - 1) + 1 < (topSideBits p q C).length := by rw [hT_len]; omega
        have ha1 : (topSideBits p q C)[q - 2 - (g.1 + p - 1)]'(by omega) = true :=
          (topSideBits_get hp hq C (by omega)).mpr
            (by rwa [show q - 2 - (q - 2 - (g.1 + p - 1)) = g.1 + p - 1 by omega])
        have ha2 : (topSideBits p q C)[q - 2 - (g.1 + p - 1) + 1]'hi1 = true :=
          (topSideBits_get hp hq C (by omega)).mpr
            (by rwa [show q - 2 - (q - 2 - (g.1 + p - 1) + 1) = g.1 + p - 2 by omega])
        refine ⟨List.mem_filter.mpr ⟨List.mem_range.mpr hlt, ?_⟩, rfl⟩
        rw [adjTT, dite_eq_left_of_eq_true (eq_true hi1), ha1, ha2]; rfl)
      (fun g₁ hg1 g₂ hg2 heq => by
        obtain ⟨hg1', hw1, _⟩ := hB_hw g₁ hg1; obtain ⟨hg2', hw2, _⟩ := hB_hw g₂ hg2
        have h21 := (internalGaps_spec hg1').2.1; have h22 := (internalGaps_spec hg2').2.1
        simp [botSideBits, bdySlice] at h21 h22; exact Prod.ext (by omega) (by omega))
      (fun j hj => by
        simp only [topTT, List.mem_filter, List.mem_range] at hj
        have hi1 : j + 1 < (topSideBits p q C).length := by rw [hT_len]; omega
        have hadj := hj.2; dsimp only [adjTT] at hadj
        rw [dite_eq_left_of_eq_true (eq_true hi1), Bool.and_eq_true] at hadj
        let k := q + p - 4 + j
        have hk : k < bdyRingLen p q := by simp [k, bdyRingLen]; omega
        have hk1 : k + 1 < bdyRingLen p q := by simp [k, bdyRingLen]; omega
        have hbit1 : bdyBit p q C k = true := by
          have h1 := hadj.1; simp only [topSideBits, bdySlice, List.getElem_map, List.getElem_range] at h1
          rwa [Nat.mod_eq_of_lt hk] at h1
        have hbit2 : bdyBit p q C ((k + 1) % bdyRingLen p q) = true := by
          have h2 := hadj.2; simp only [topSideBits, bdySlice, List.getElem_map, List.getElem_range] at h2
          rw [show q + p - 4 + (j + 1) = k + 1 by dsimp [k]; omega] at h2; exact h2
        rcases hc10.tt_eq_fence2 k hk hbit1 hbit2 with ⟨_, _, _, _, _, hkq⟩ | ⟨g, hg, hw, hkeq, _⟩
        · dsimp [k] at hkq; omega
        · have hj_eq : j = q - 2 - (g.1 + p - 1) := by dsimp [k] at hkeq; omega
          have hg2 := (internalGaps_spec hg).2.1; simp [botSideBits, bdySlice] at hg2
          have hcT1 : MaxBiclique.c4 (g.1 + p - 2) (p - 2) ∈ C := by
            have := (topSideBits_get hp hq C (by omega)).mp hadj.2
            rwa [show q - 2 - (j + 1) = g.1 + p - 2 by omega] at this
          have hcT2 : MaxBiclique.c4 (g.1 + p - 1) (p - 2) ∈ C := by
            have := (topSideBits_get hp hq C (by omega)).mp hadj.1
            rwa [show q - 2 - j = g.1 + p - 1 by omega] at this
          refine ⟨g, List.mem_filter.mpr ⟨hg, ?_⟩, hj_eq.symm⟩
          simp only [Bool.not_eq_true']
          cases ha : nsV.any (fun e => inBotGapCone g.1 g.2 e) with
          | false => rfl
          | true =>
            obtain ⟨e, he, hcone⟩ := List.any_eq_true.mp ha
            simp only [nsV, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at he
            obtain ⟨_, hx1_le, hx0, hx1, hno⟩ := botSideBits_gap_c4 hp hq hg
            exact False.elim (botTopTT_cone_clean hp hq hpe hC hlen hL5 hc10.no_horiz_extra
              hx1_le hx0 hx1 hno hw hcT1 hcT2 he.1 hcone he.2.2))
    simpa [listSum_const] using h1
  have hsum : gapWidthSum B_TT = B_TT.length * (2 * (p - 2)) := by
    rw [gapWidthSum, listSum_congr (fun g hg => (hB_hw g hg).2.1), listSum_const]
  exact ⟨by omega, hsum⟩

-- Half-turn rotation matches `inBotGapCone` on `flipMaxB` with `inTopGapCone`.
private theorem nsV_flip_any_iff {p q : Nat} (hp : 4 ≤ p) (hq : p ≤ q) {C : List MaxBiclique}
    (hIn : ∀ b ∈ C, b.inGrid p q = true) (g : Nat × Nat) :
    ((nonSpecialEdges p q).filter (fun e => !e.isHoriz && decide (1 ≤ extraMult p q (C.map (flipMaxB p q)) e))).any
        (fun e => inBotGapCone g.1 g.2 e) =
      ((nonSpecialEdges p q).filter (fun e => !e.isHoriz && decide (1 ≤ extraMult p q C e))).any
        (fun e => inTopGapCone p q g.1 g.2 e) := by
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  let mkFlip := fun (e : GridEdge) (he : e ∈ nonSpecialEdges p q) =>
    (mem_nonSpecialEdges_iff p q _).mpr ⟨flipEdge_inGrid ((mem_nonSpecialEdges_iff p q _).mp he).1, by
      rw [← inSpecialEdges_flip (flipEdge_inGrid ((mem_nonSpecialEdges_iff p q _).mp he).1),
        flipEdge_invol ((mem_nonSpecialEdges_iff p q _).mp he).1]; exact ((mem_nonSpecialEdges_iff p q _).mp he).2⟩
  constructor <;> rintro ⟨e, he, hc⟩ <;>
    simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at he <;>
    refine ⟨flipEdge p q e, List.mem_filter.mpr ⟨mkFlip e he.1, ?_⟩, ?_⟩
  · have hxm := extraMult_flip hp hq hIn (flipEdge_inGrid ((mem_nonSpecialEdges_iff p q _).mp he.1).1)
    rw [flipEdge_invol ((mem_nonSpecialEdges_iff p q _).mp he.1).1] at hxm
    simp [show (flipEdge p q e).isHoriz = e.isHoriz by cases e <;> rfl, he.2.1, ← hxm, he.2.2]
  · simp [inTopGapCone, flipEdge_invol ((mem_nonSpecialEdges_iff p q _).mp he.1).1, hc]
  · simp [show (flipEdge p q e).isHoriz = e.isHoriz by cases e <;> rfl, he.2.1,
      extraMult_flip hp hq hIn ((mem_nonSpecialEdges_iff p q _).mp he.1).1, he.2.2]
  · simpa [inTopGapCone] using hc

/-- **Claim 11:** On `S(G_{p,q})`-minimal covers (`4 ≤ p ≤ q`, even `p`),
`q - 1 = k*(p - 1) + 2*l` for some `l < k`. -/
theorem claim11_arithmetic_decomposition {p q : Nat} (hp : 4 ≤ p) (hq : p ≤ q) (hpe : p % 2 = 0)
    {C : List MaxBiclique} (hC : IsProperMaxCover p q C) (hlen : C.length = p * q / 2 - 1)
    (hL5 : Lemma5Props p q C) (hc10 : Claim10Props p q C) :
    ∃ k l : Nat, l < k ∧ q - 1 = k * (p - 1) + 2 * l := by
  let B := botSideBits p q C; let T := topSideBits p q C
  let nsV := (nonSpecialEdges p q).filter (fun e => !e.isHoriz && decide (1 ≤ extraMult p q C e))
  have hnsV_nd : nsV.Nodup := nodup_filter_list _ (nonSpecialEdges_nodup p q)
  let pB : Nat × Nat → Bool := fun g => nsV.any (fun e => inBotGapCone g.1 g.2 e)
  let pT : Nat × Nat → Bool := fun g => nsV.any (fun e => inTopGapCone p q g.1 g.2 e)
  let B_cone := (internalGaps B).filter pB; let B_TT := (internalGaps B).filter (fun g => !pB g)
  let T_cone := (internalGaps T).filter pT; let T_TT := (internalGaps T).filter (fun g => !pT g)
  have hsplit_len : ∀ {gs : List (Nat × Nat)} (pr : Nat × Nat → Bool),
      gs.length = (gs.filter pr).length + (gs.filter (fun g => !pr g)).length := fun {gs} pr => by
    induction gs with
    | nil => rfl
    | cons a t ih =>
      cases h : pr a with
      | true => simp [h, ih]; omega
      | false => simp [h, ih]; omega
  have hsplit_gap : ∀ {gs : List (Nat × Nat)} (pr : Nat × Nat → Bool),
      gapWidthSum gs = gapWidthSum (gs.filter pr) + gapWidthSum (gs.filter (fun g => !pr g)) := fun {gs} pr => by
    rw [gapWidthSum, gapWidthSum, gapWidthSum, listSum_filter, listSum_filter, ← listSum_add]
    exact listSum_congr fun g _ => by cases pr g <;> simp
  have hB_tot := list_length_eq_margins_gaps_trues B hc10.bot_mem_true
  have hT_tot := list_length_eq_margins_gaps_trues T hc10.top_mem_true
  have hB_len : B.length = q - 1 := by simp [B, botSideBits, bdySlice]
  have hT_len : T.length = q - 1 := by simp [T, topSideBits, bdySlice]
  have hm := margins_sum_eq hp hq hpe hC hlen
  have htrB := trueRunCount_pos_of_mem_true hc10.bot_mem_true
  have htrT := trueRunCount_pos_of_mem_true hc10.top_mem_true
  have hgB_len : trueRunCount B = B_cone.length + B_TT.length + 1 := by
    have h1 := internalGaps_length B; rw [hsplit_len pB] at h1; dsimp only [B, B_cone, B_TT] at *; omega
  have hgT_len : trueRunCount T = T_cone.length + T_TT.length + 1 := by
    have h1 := internalGaps_length T; rw [hsplit_len pT] at h1; dsimp only [T, T_cone, T_TT] at *; omega
  have hB_tt := botTT_bij_topTT hp hq hpe hC hlen hL5 hc10
  have hT_tt : T_TT.length = countTT B ∧ gapWidthSum T_TT = T_TT.length * (2 * (p - 2)) := by
    have hIn := isProperMaxCover_all_inGrid hC
    let Cf := C.map (flipMaxB p q)
    have hCf := isProperMaxCover_flip hC; have hCfl : Cf.length = p * q / 2 - 1 := by simp [Cf, hlen]
    have hres := botTT_bij_topTT hp hq hpe hCf hCfl (lemma5Props_of_pq_half_minus_one hp hq hpe hCf hCfl)
      (claim10_staircase_decomposition hp hq hpe hCf hCfl)
    dsimp only at hres
    have hflt_eq : (internalGaps (botSideBits p q Cf)).filter (fun g => !((nonSpecialEdges p q).filter
        (fun e => !e.isHoriz && decide (1 ≤ extraMult p q Cf e))).any (fun e => inBotGapCone g.1 g.2 e)) = T_TT := by
      rw [botSideBits_flip hp hq hIn]
      exact List.filter_congr fun g _ => by simp only [pT, nsV]; rw [nsV_flip_any_iff hp hq hIn g]
    rw [hflt_eq, topSideBits_flip hp hq hIn] at hres; exact hres
  have hCB := cone_bij_sum hnsV_nd (internalGaps_nodup B) (internalGaps_pairwise B)
    (fun g e => inBotGapCone g.1 g.2 e)
    (fun {a b e} h hc1 hc2 => by
      have hd := botGapCone_disjoint (x₀ := a.1) (x₁' := b.2) h (e := e); simp [hc1, hc2] at hd)
    (fun e he => by
      simp only [nsV, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at he
      exact hc10.extra_in_botCone e he.1 he.2.2)
    (fun g hg e₁ he1 e₂ he2 hc1 hc2 => by
      simp only [nsV, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at he1 he2
      exact hc10.botCone_uniq g hg e₁ he1.1 e₂ he2.1 hc1 hc2 he1.2.2 he2.2.2)
  have hCT := cone_bij_sum hnsV_nd (internalGaps_nodup T) (internalGaps_pairwise T)
    (fun g e => inTopGapCone p q g.1 g.2 e)
    (fun {a b e} h hc1 hc2 => by
      have hd := botGapCone_disjoint (x₀ := a.1) (x₁' := b.2) h (e := flipEdge p q e)
      simp only [inTopGapCone] at hc1 hc2; simp [hc1, hc2] at hd)
    (fun e he => by
      simp only [nsV, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at he
      exact hc10.extra_in_topCone e he.1 he.2.2)
    (fun g hg e₁ he1 e₂ he2 hc1 hc2 => by
      simp only [nsV, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at he1 he2
      exact hc10.topCone_uniq g hg e₁ he1.1 e₂ he2.1 hc1 hc2 he1.2.2 he2.2.2)
  let findB (e : GridEdge) := ((internalGaps B).find? (fun g => inBotGapCone g.1 g.2 e)).getD (0, 0)
  let findT (e : GridEdge) := ((internalGaps T).find? (fun g => inTopGapCone p q g.1 g.2 e)).getD (0, 0)
  have hB_cone_len : B_cone.length = nsV.length := by
    have h1 := hCB.2 (fun _ => 1) (fun _ => 1) (fun _ _ => rfl); simpa [listSum_const] using h1
  have hT_cone_len : T_cone.length = nsV.length := by
    have h1 := hCT.2 (fun _ => 1) (fun _ => 1) (fun _ _ => rfl); simpa [listSum_const] using h1
  let wSum (e : GridEdge) : Nat := ((findB e).2 - (findB e).1 - 1) + ((findT e).2 - (findT e).1 - 1)
  let l := (nsV.filter (fun e => decide (wSum e ≠ 2 * (p - 2)))).length
  have hcone_sum : gapWidthSum B_cone + gapWidthSum T_cone = nsV.length * (2 * (p - 2)) + 4 * l := by
    have hBg := hCB.2 (fun g => g.2 - g.1 - 1) (fun e => (findB e).2 - (findB e).1 - 1) (fun _ _ => rfl)
    have hTg := hCT.2 (fun g => g.2 - g.1 - 1) (fun e => (findT e).2 - (findT e).1 - 1) (fun _ _ => rfl)
    have hBc_eq : B_cone = (internalGaps B).filter (fun g => nsV.any (fun e => inBotGapCone g.1 g.2 e)) := rfl
    have hTc_eq : T_cone = (internalGaps T).filter (fun g => nsV.any (fun e => inTopGapCone p q g.1 g.2 e)) := rfl
    rw [gapWidthSum, gapWidthSum, hBc_eq, hTc_eq, hBg, hTg, ← listSum_add]
    have hcon := listSum_congr (l := nsV)
      (f := fun e => ((findB e).2 - (findB e).1 - 1) + ((findT e).2 - (findT e).1 - 1))
      (g := fun e => 2 * (p - 2) + if decide (wSum e ≠ 2 * (p - 2)) then 4 else 0) fun e he => by
      have he' := List.mem_filter.mp he
      cases e with
      | horiz _ _ => simp [GridEdge.isHoriz] at he'
      | vert xS yS =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at he'
        have hfb := hCB.1 _ he; have hft := hCT.1 _ he
        rcases doubleStaircase_width_dichotomy hp hq hpe hC hlen hL5 hc10 he'.1 he'.2.2
          (List.mem_filter.mp hfb.1).1 hfb.2 (List.mem_filter.mp hft.1).1 hft.2 with hsum | hsum
        · dsimp only [findB, findT] at hsum ⊢
          have hw : decide (wSum (.vert xS yS) ≠ 2 * (p - 2)) = false :=
            Bool.eq_false_iff.mpr fun hd => of_decide_eq_true hd (by dsimp only [wSum, findB, findT]; exact hsum)
          rw [hw]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact hsum
        · dsimp only [findB, findT] at hsum ⊢
          have hw : decide (wSum (.vert xS yS) ≠ 2 * (p - 2)) = true :=
            decide_eq_true fun h => by dsimp only [wSum, findB, findT] at h; omega
          rw [hw]; simp only [↓reduceIte]; exact hsum
    rw [hcon, listSum_add, listSum_const, ← listSum_filter, listSum_const]; omega
  let k := 1 + nsV.length + B_TT.length + T_TT.length
  have hl_lt : l < k := Nat.lt_of_le_of_lt
    (List.length_filter_le (fun e => decide (wSum e ≠ 2 * (p - 2))) nsV) (by dsimp only [k]; omega)
  have h2q : 2 * (q - 1) = 2 * (k * (p - 1)) + 4 * l := by
    have hB_g := hsplit_gap pB (gs := internalGaps B); have hT_g := hsplit_gap pT (gs := internalGaps T)
    have hctB := countTrue_eq_trueRunCount_add_countTT B; have hctT := countTrue_eq_trueRunCount_add_countTT T
    have hk_eq : k = 1 + nsV.length + B_TT.length + T_TT.length := rfl
    have hmul : 2 * (k * (p - 1)) = 2 * (p - 2) + nsV.length * (2 * (p - 2)) +
        B_TT.length * (2 * (p - 2)) + T_TT.length * (2 * (p - 2)) + 2 * k := by
      have hp_sub : p - 1 = (p - 2) + 1 := by omega
      rw [hp_sub, Nat.mul_add, Nat.mul_one, Nat.mul_add]
      have h1 : k * (p - 2) =
          (p - 2) + nsV.length * (p - 2) + B_TT.length * (p - 2) + T_TT.length * (p - 2) := by
        rw [hk_eq, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]
      rw [h1]; simp only [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm _ 2]
    have hB_cone_eq : (internalGaps B).filter pB = B_cone := rfl
    have hT_cone_eq : (internalGaps T).filter pT = T_cone := rfl
    have hB_tt_eq : (internalGaps B).filter (fun g => !pB g) = B_TT := rfl
    have hT_tt_eq : (internalGaps T).filter (fun g => !pT g) = T_TT := rfl
    rw [hB_cone_eq, hB_tt_eq] at hB_g; rw [hT_cone_eq, hT_tt_eq] at hT_g
    rw [hB_cone_len] at hgB_len; rw [hT_cone_len] at hgT_len
    have htot : B.length + T.length =
        (leadingFalse B + trailingFalse T) + (trailingFalse B + leadingFalse T) +
          gapWidthSum (internalGaps B) + gapWidthSum (internalGaps T) + countTrue B + countTrue T := by
      omega
    rw [hB_len, hT_len, hB_g, hT_g, hctB, hctT] at htot
    change trueRunCount B = nsV.length + B_TT.length + 1 at hgB_len
    change trueRunCount T = nsV.length + T_TT.length + 1 at hgT_len
    change leadingFalse B + trailingFalse T = p - 2 ∧ trailingFalse B + leadingFalse T = p - 2 at hm
    change B_TT.length = countTT T ∧ gapWidthSum B_TT = B_TT.length * (2 * (p - 2)) at hB_tt
    change T_TT.length = countTT B ∧ gapWidthSum T_TT = T_TT.length * (2 * (p - 2)) at hT_tt
    omega
  exact ⟨k, l, hl_lt, by omega⟩

/-- **Lemma 6:** `bc(G_{p,q}) = p*q/2 - 1` on even `4 ≤ p ≤ q` forces `q - 1 = k*(p - 1) + 2*l` (`l < k`). -/
theorem lemma6_necessary_even_grid {p q : Nat} (hp : 4 ≤ p) (hq : p ≤ q) (hpe : p % 2 = 0)
    (hcov : HasBicliqueCoverSize p q (p * q / 2 - 1)) :
    ∃ k l : Nat, l < k ∧ q - 1 = k * (p - 1) + 2 * l := by
  have hbc : IsBicliqueCoveringNumber p q (p * q / 2 - 1) :=
    ⟨hcov, fun m hm => by simpa [hpe] using lemma3_lower_bound (by omega) hq hm⟩
  obtain ⟨C, hlen, hC⟩ := exact_length_properMaxCover_of_bc (by omega) (by omega) hbc
  exact claim11_arithmetic_decomposition hp hq hpe hC hlen
    (lemma5Props_of_pq_half_minus_one hp hq hpe hC hlen) (claim10_staircase_decomposition hp hq hpe hC hlen)

/-- Computable Frobenius-coin check (`q - 1 = k*(p - 1) + 2*l` with `l < k`) for even grids. -/
def ghm19HasEvenReduction (p q : Nat) : Bool :=
  (List.range q).any fun k => (List.range k).any fun l => decide (q - 1 = k * (p - 1) + 2 * l)

/-- Closed-form biclique covering number `bc(G_{p,q})` for `1 ≤ p ≤ q` (Theorem 1). -/
def ghm19BicliqueNum (p q : Nat) : Nat :=
  if p % 2 = 0 && ghm19HasEvenReduction p q then (p * q) / 2 - 1 else (p * q) / 2

-- Equivalence between computable `ghm19HasEvenReduction` and the existential Frobenius equation.
private theorem ghm19HasEvenReduction_iff {p q : Nat} (hp : 2 ≤ p) (hq : p ≤ q) :
    ghm19HasEvenReduction p q = true ↔ ∃ k l : Nat, l < k ∧ q - 1 = k * (p - 1) + 2 * l := by
  simp only [ghm19HasEvenReduction, List.any_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨k, _, l, hlk, hq_eq⟩; exact ⟨k, l, hlk, hq_eq⟩
  · rintro ⟨k, l, hlk, hq_eq⟩
    have hkp : k ≤ k * (p - 1) := Nat.le_mul_of_pos_right k (by omega)
    exact ⟨k, by omega, l, hlk, hq_eq⟩

/-- **Theorem 1:** Exact biclique covering number `bc(G_{p,q})` for all `1 ≤ p ≤ q`. -/
theorem theorem1_exact_bc {p q : Nat} (hp : 1 ≤ p) (hq : p ≤ q) :
    IsBicliqueCoveringNumber p q (ghm19BicliqueNum p q) := by
  by_cases hpe : p % 2 = 0
  · by_cases hred : ghm19HasEvenReduction p q = true
    · simp only [ghm19BicliqueNum, hpe, hred, Bool.and_self, decide_true, ↓reduceIte]
      have hp2 : 2 ≤ p := by omega
      obtain ⟨k, l, hlk, hq_eq⟩ := (ghm19HasEvenReduction_iff hp2 hq).mp hred
      exact lemma4_exact_bc hp2 hpe hlk hq_eq
    · simp only [ghm19BicliqueNum, hpe, decide_true, Bool.true_and,
        Bool.eq_false_iff.mpr hred, Bool.false_eq_true, ↓reduceIte]
      have hp4 : 4 ≤ p := by
        apply Classical.byContradiction; intro hlt; have hp2 : p = 2 := by omega
        subst hp2; exact hred ((ghm19HasEvenReduction_iff (by omega) hq).mpr ⟨q - 1, 0, by omega, by omega⟩)
      refine ⟨lemma2_upper_bound hp (by omega), fun m hm => ?_⟩
      have hlb : p * q / 2 - 1 ≤ m := by simpa [hpe] using lemma3_lower_bound hp hq hm
      apply Classical.byContradiction; intro hm_lt
      have hmeq : m = p * q / 2 - 1 := by omega
      subst hmeq
      exact hred ((ghm19HasEvenReduction_iff (by omega) hq).mpr (lemma6_necessary_even_grid hp4 hq hpe hm))
  · simp only [ghm19BicliqueNum, hpe, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have hp_odd : p % 2 = 1 := by omega
    exact ⟨lemma2_upper_bound hp (by omega), fun m hm => by simpa [hp_odd] using lemma3_lower_bound hp hq hm⟩

/-- Frobenius threshold (`q ≥ p*(p - 1)`) and sharp sub-threshold (`q = p*(p - 1) - 1`). -/
theorem theorem1_frobenius_threshold {p q : Nat} (hp : 4 ≤ p) (hpe : p % 2 = 0) :
    (p * (p - 1) ≤ q → IsBicliqueCoveringNumber p q (p * q / 2 - 1)) ∧
    IsBicliqueCoveringNumber p (p * (p - 1) - 1) (p * (p * (p - 1) - 1) / 2) := by
  constructor
  · intro hq
    obtain ⟨k, l, hlk, hq_eq⟩ := frobenius_threshold_nat (by omega) hpe hq
    exact lemma4_exact_bc (by omega) hpe hlk hq_eq
  · have hq4 : p ≤ p * (p - 1) - 1 := by
      have hm : p * 3 ≤ p * (p - 1) := Nat.mul_le_mul_left p (show 3 ≤ p - 1 by omega); omega
    have hno : ¬ ∃ k l : Nat, l < k ∧ (p * (p - 1) - 1) - 1 = k * (p - 1) + 2 * l := by
      rintro ⟨k, l, hlk, heq⟩; exact frobenius_sharp_sub_one hp hpe k l hlk heq
    have hred : ghm19HasEvenReduction p (p * (p - 1) - 1) = false := by
      cases h : ghm19HasEvenReduction p (p * (p - 1) - 1) with
      | false => rfl
      | true => exact False.elim (hno ((ghm19HasEvenReduction_iff (by omega) hq4).mp h))
    simpa [ghm19BicliqueNum, hpe, hred] using theorem1_exact_bc (p := p) (q := p * (p - 1) - 1) (by omega) hq4

/-- Exact biclique covering number `bc(G_{p,q})` for arbitrary grid dimensions `1 ≤ p` and `1 ≤ q`. -/
theorem theorem1_all_dims {p q : Nat} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    IsBicliqueCoveringNumber p q (ghm19BicliqueNum (min p q) (max p q)) := by
  by_cases hpq : p ≤ q
  · rw [Nat.min_eq_left hpq, Nat.max_eq_right hpq]; exact theorem1_exact_bc hp hpq
  · rw [Nat.min_eq_right (by omega), Nat.max_eq_left (by omega)]
    exact (isBicliqueCoveringNumber_transpose q p _).mp (theorem1_exact_bc hq (by omega))

/-! ## Section 2: Boolean Bipartite Adjacency-Matrix 1-Rectangle Covers -/

/-- Parity indicator distinguishing the two color classes of $G_{p,q}$ (`(x + y) % 2 = 0`). -/
def isEvenVert (v : GridVert) : Bool :=
  decide ((v.1 + v.2) % 2 = 0)

/-- Grid adjacency always flips vertex parity `isEvenVert`. -/
theorem gridAdj_flips_evenVert {u v : GridVert} (hadj : gridAdj u v = true) :
    isEvenVert u = !isEvenVert v := by
  rcases u with ⟨ux, uy⟩; rcases v with ⟨vx, vy⟩
  simp only [gridAdj, decide_eq_true_eq] at hadj
  rw [Bool.eq_iff_iff]
  simp only [Bool.not_eq_true', isEvenVert, decide_eq_true_eq, decide_eq_false_iff_not]
  omega

/-- Bipartite reduced biadjacency matrix of $G_{p,q}$ indexed by even vertices `u` and odd vertices `v`. -/
def gridBiadj (p q : Nat) (u v : GridVert) : Bool :=
  inGridVert p q u && isEvenVert u && inGridVert p q v && !isEvenVert v && gridAdj u v

/-- A monochromatic `1`-rectangle `R = rows × cols` inside the reduced biadjacency matrix `gridBiadj p q`. -/
structure BiadjRect (p q : Nat) where
  -- Row vertex set (all even-parity in-grid vertices).
  rows : List GridVert
  -- Column vertex set (all odd-parity in-grid vertices).
  cols : List GridVert
  -- Nonemptiness of the row set.
  rows_nonempty : rows ≠ []
  -- Nonemptiness of the column set.
  cols_nonempty : cols ≠ []
  -- Every row vertex is in $G_{p,q}$ and has even parity.
  rows_even : ∀ u ∈ rows, inGridVert p q u = true ∧ isEvenVert u = true
  -- Every column vertex is in $G_{p,q}$ and has odd parity.
  cols_odd : ∀ v ∈ cols, inGridVert p q v = true ∧ isEvenVert v = false
  -- All `(u, v) ∈ rows × cols` are `1`-entries of `gridBiadj p q`.
  complete : ∀ u ∈ rows, ∀ v ∈ cols, gridAdj u v = true

/-- True iff `Rs` covers every `1`-entry of `gridBiadj p q`. -/
def IsBiadjRectCover (p q : Nat) (Rs : List (BiadjRect p q)) : Prop :=
  ∀ u v : GridVert, gridBiadj p q u v = true → ∃ R ∈ Rs, u ∈ R.rows ∧ v ∈ R.cols

/-- True iff `gridBiadj p q` admits a `1`-rectangle cover of size at most `k`. -/
def HasBiadjRectCoverSize (p q k : Nat) : Prop :=
  ∃ Rs : List (BiadjRect p q), Rs.length ≤ k ∧ IsBiadjRectCover p q Rs

/-- Convert a biadjacency `1`-rectangle into a grid `Biclique p q`. -/
def BiadjRect.toBiclique {p q : Nat} (R : BiadjRect p q) : Biclique p q where
  left := R.rows
  right := R.cols
  left_nonempty := R.rows_nonempty
  right_nonempty := R.cols_nonempty
  left_in := fun u hu => (R.rows_even u hu).1
  right_in := fun v hv => (R.cols_odd v hv).1
  complete := R.complete

-- Uniform side parity helper for `Biclique`: every vertex in `K.left` has the same parity as `K.left.head`.
private theorem biclique_left_parity_eq {p q : Nat} (K : Biclique p q) {u : GridVert} (hu : u ∈ K.left) :
    isEvenVert u = isEvenVert (K.left.head K.left_nonempty) := by
  have hr : K.right ≠ [] := K.right_nonempty
  cases h : K.right with
  | nil => exact False.elim (hr h)
  | cons v₀ _ =>
    have hv0 : v₀ ∈ K.right := by rw [h]; exact List.mem_cons_self
    have hh : K.left.head K.left_nonempty ∈ K.left := List.head_mem K.left_nonempty
    have h1 := gridAdj_flips_evenVert (K.complete u hu v₀ hv0)
    have h2 := gridAdj_flips_evenVert (K.complete _ hh v₀ hv0)
    rw [h1, h2]

-- Uniform opposite parity helper for `Biclique.right`.
private theorem biclique_right_parity_eq {p q : Nat} (K : Biclique p q) {v : GridVert} (hv : v ∈ K.right) :
    isEvenVert v = !isEvenVert (K.left.head K.left_nonempty) := by
  have hh : K.left.head K.left_nonempty ∈ K.left := List.head_mem K.left_nonempty
  have h1 := gridAdj_flips_evenVert (K.complete _ hh v hv)
  cases he1 : isEvenVert (K.left.head K.left_nonempty) <;>
    cases he2 : isEvenVert v <;> simp_all

/-- Orient a grid biclique `K` so its even side becomes `rows` and its odd side becomes `cols`. -/
def BiadjRect.ofBiclique {p q : Nat} (K : Biclique p q) : BiadjRect p q :=
  if h : isEvenVert (K.left.head K.left_nonempty) = true then
    { rows := K.left
      cols := K.right
      rows_nonempty := K.left_nonempty
      cols_nonempty := K.right_nonempty
      rows_even := fun u hu => ⟨K.left_in u hu, by rw [biclique_left_parity_eq K hu, h]⟩
      cols_odd := fun v hv => ⟨K.right_in v hv, by rw [biclique_right_parity_eq K hv, h]; rfl⟩
      complete := K.complete }
  else
    { rows := K.right
      cols := K.left
      rows_nonempty := K.right_nonempty
      cols_nonempty := K.left_nonempty
      rows_even := fun v hv => ⟨K.right_in v hv, by
        rw [biclique_right_parity_eq K hv, Bool.eq_false_iff.mpr h]; rfl⟩
      cols_odd := fun u hu => ⟨K.left_in u hu, by
        rw [biclique_left_parity_eq K hu, Bool.eq_false_iff.mpr h]⟩
      complete := fun v hv u hu => by rw [gridAdj_symm]; exact K.complete u hu v hv }

/-- **Adjacency 1-Rectangle Cover Equivalence:** covering `gridBiadj p q` with `≤ k`
monochromatic `1`-rectangles is equivalent to `HasBicliqueCoverSize p q k`. -/
theorem adjRectCover_iff_bicliqueCover (p q k : Nat) :
    HasBiadjRectCoverSize p q k ↔ HasBicliqueCoverSize p q k := by
  constructor
  · rintro ⟨Rs, hlen, hcov⟩
    refine ⟨Rs.map BiadjRect.toBiclique, by simp [hlen], fun e he => ?_⟩
    obtain ⟨hu, hv, hadj⟩ := GridEdge.endpoints_inGrid_and_adj he
    by_cases hev : isEvenVert e.endpoints.1 = true
    · have ho : isEvenVert e.endpoints.2 = false := by
        have := gridAdj_flips_evenVert hadj; cases h2 : isEvenVert e.endpoints.2 <;> simp_all
      obtain ⟨R, hR, huR, hvR⟩ := hcov e.endpoints.1 e.endpoints.2
        (by simp [gridBiadj, hu, hev, hv, ho, hadj])
      refine ⟨R.toBiclique, List.mem_map.mpr ⟨R, hR, rfl⟩, ?_⟩
      simp [Biclique.coversEdge, BiadjRect.toBiclique, he, huR, hvR]
    · have ho : isEvenVert e.endpoints.1 = false := Bool.eq_false_iff.mpr hev
      have hev2 : isEvenVert e.endpoints.2 = true := by
        have := gridAdj_flips_evenVert hadj; cases h2 : isEvenVert e.endpoints.2 <;> simp_all
      have hadj' : gridAdj e.endpoints.2 e.endpoints.1 = true := by rw [gridAdj_symm]; exact hadj
      obtain ⟨R, hR, hvR, huR⟩ := hcov e.endpoints.2 e.endpoints.1
        (by simp [gridBiadj, hv, hev2, hu, ho, hadj'])
      refine ⟨R.toBiclique, List.mem_map.mpr ⟨R, hR, rfl⟩, ?_⟩
      simp [Biclique.coversEdge, BiadjRect.toBiclique, he, huR, hvR]
  · rintro ⟨C, hlen, hcov⟩
    refine ⟨C.map BiadjRect.ofBiclique, by simp [hlen], fun u v huv => ?_⟩
    simp only [gridBiadj, Bool.and_eq_true, Bool.not_eq_true'] at huv
    obtain ⟨⟨⟨⟨hu, hevu⟩, hv⟩, hevv⟩, hadj⟩ := huv
    obtain ⟨e, he_in, he_ep⟩ := GridEdge.exists_edge_of_adj hu hv hadj
    obtain ⟨K, hKC, hKcov⟩ := hcov e he_in
    refine ⟨BiadjRect.ofBiclique K, List.mem_map.mpr ⟨K, hKC, rfl⟩, ?_⟩
    simp only [Biclique.coversEdge, he_in, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at hKcov
    simp only [GridEdge.hasEndpoints, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at he_ep
    have hmem : (u ∈ K.left ∧ v ∈ K.right) ∨ (v ∈ K.left ∧ u ∈ K.right) := by
      rcases he_ep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hKcov
      · exact hKcov.symm
    dsimp only [BiadjRect.ofBiclique]
    split
    · next hhead =>
      rcases hmem with ⟨huL, hvR⟩ | ⟨hvL, huR⟩
      · exact ⟨huL, hvR⟩
      · exfalso
        have hp := biclique_left_parity_eq K hvL
        rw [hhead, hevv] at hp; cases hp
    · next hhead =>
      rcases hmem with ⟨huL, hvR⟩ | ⟨hvL, huR⟩
      · exfalso
        have hp := biclique_left_parity_eq K huL
        rw [Bool.eq_false_iff.mpr hhead, hevu] at hp; cases hp
      · exact ⟨huR, hvL⟩

/-! ## Section 3: Discrete `2^k` Boolean-Rank / Row-Signature Lower Bound (Pure `Nat`) -/

-- Split filter length identity.
private theorem filter_length_split {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases h : p a
    · simp [h] at *; omega
    · simp [h] at *; omega

/-- Any duplicate-free list of length-`m` Boolean vectors has at most `2 ^ m` elements. -/
theorem distinct_boolLists_length_le_pow2 :
    ∀ (m : Nat) (L : List (List Bool)),
      L.Nodup → (∀ xs ∈ L, xs.length = m) → L.length ≤ 2 ^ m := by
  intro m
  induction m with
  | zero =>
    intro L hnd hlen
    cases L with
    | nil => simp
    | cons a t =>
      cases t with
      | nil => simp
      | cons b _ =>
        exfalso
        have ha : a = [] := List.eq_nil_of_length_eq_zero (hlen a List.mem_cons_self)
        have hb : b = [] := List.eq_nil_of_length_eq_zero (hlen b (List.mem_cons_of_mem _ List.mem_cons_self))
        subst ha hb; simp at hnd
  | succ m ih =>
    intro L hnd hlen
    have hinj : ∀ b : Bool, ∀ x ∈ L.filter (fun xs => xs.headD false == b),
        ∀ y ∈ L.filter (fun xs => xs.headD false == b), x.tail = y.tail → x = y := by
      intro b x hx y hy htl
      have hx' := List.mem_filter.mp hx; have hy' := List.mem_filter.mp hy
      have hlenx := hlen x hx'.1; have hleny := hlen y hy'.1
      cases x with
      | nil => simp at hlenx
      | cons hx0 tx =>
        cases y with
        | nil => simp at hleny
        | cons hy0 ty =>
          simp only [List.tail_cons] at htl
          simp only [List.headD_cons, beq_iff_eq] at hx' hy'
          have : hx0 = hy0 := hx'.2.trans hy'.2.symm
          subst this htl; rfl
    have hT_len : ((L.filter (fun xs => xs.headD false == true)).map List.tail).length ≤ 2 ^ m := by
      refine ih _ ?_ ?_
      · exact nodup_map_of_injOn _ List.tail (nodup_filter_list _ hnd) (hinj true)
      · intro ts hts
        obtain ⟨xs, hxs, rfl⟩ := List.mem_map.mp hts
        have := hlen xs (List.mem_filter.mp hxs).1
        cases xs with
        | nil => simp at this
        | cons _ _ => simp only [List.tail_cons, List.length_cons] at *; omega
    have hF_len : ((L.filter (fun xs => xs.headD false == false)).map List.tail).length ≤ 2 ^ m := by
      refine ih _ ?_ ?_
      · exact nodup_map_of_injOn _ List.tail (nodup_filter_list _ hnd) (hinj false)
      · intro ts hts
        obtain ⟨xs, hxs, rfl⟩ := List.mem_map.mp hts
        have := hlen xs (List.mem_filter.mp hxs).1
        cases xs with
        | nil => simp at this
        | cons _ _ => simp only [List.tail_cons, List.length_cons] at *; omega
    have hsplit := filter_length_split L (fun xs : List Bool => xs.headD false)
    have heqT : L.filter (fun xs : List Bool => xs.headD false == true) =
        L.filter (fun xs => xs.headD false) := by
      apply List.filter_congr; intro xs _; simp
    have heqF : L.filter (fun xs : List Bool => xs.headD false == false) =
        L.filter (fun xs => !xs.headD false) := by
      apply List.filter_congr; intro xs _; cases xs.headD false <;> rfl
    simp only [List.length_map] at hT_len hF_len
    rw [heqT] at hT_len; rw [heqF] at hF_len
    rw [Nat.pow_succ]; omega

/-- Boolean row-signature vector induced on vertex `u` by `1`-rectangle cover `Rs`. -/
def rectRowSig {p q : Nat} (Rs : List (BiadjRect p q)) (u : GridVert) : List Bool :=
  Rs.map (fun R => decide (u ∈ R.rows))

-- Equal `rectRowSig` implies identical membership across all rectangles in `Rs`.
private theorem mem_of_rectRowSig_eq {p q : Nat} {Rs : List (BiadjRect p q)} {u₁ u₂ : GridVert}
    (heq : rectRowSig Rs u₁ = rectRowSig Rs u₂) {R : BiadjRect p q} (hR : R ∈ Rs)
    (hu1 : u₁ ∈ R.rows) : u₂ ∈ R.rows := by
  induction Rs with
  | nil => cases hR
  | cons a t ih =>
    simp only [rectRowSig, List.map_cons, List.cons.injEq, decide_eq_decide] at heq
    rcases List.mem_cons.mp hR with rfl | ht
    · exact heq.1.mp hu1
    · exact ih heq.2 ht

/-- Distinct rows of `gridBiadj p q` must have distinct Boolean row signatures `rectRowSig Rs`. -/
theorem rowSig_ne_of_biadj_ne {p q : Nat} {Rs : List (BiadjRect p q)} (hcov : IsBiadjRectCover p q Rs)
    {u₁ u₂ : GridVert} (hdiff : ∃ v, gridBiadj p q u₁ v ≠ gridBiadj p q u₂ v) :
    rectRowSig Rs u₁ ≠ rectRowSig Rs u₂ := by
  intro heq; obtain ⟨v, hv⟩ := hdiff
  cases h1 : gridBiadj p q u₁ v <;> cases h2 : gridBiadj p q u₂ v
  · rw [h1, h2] at hv; exact hv rfl
  · obtain ⟨R, hR, hu2, hvR⟩ := hcov u₂ v h2
    have hu1 : u₁ ∈ R.rows := mem_of_rectRowSig_eq heq.symm hR hu2
    have htr : gridBiadj p q u₁ v = true := by
      simp [gridBiadj, (R.rows_even u₁ hu1).1, (R.rows_even u₁ hu1).2,
        (R.cols_odd v hvR).1, (R.cols_odd v hvR).2, R.complete u₁ hu1 v hvR]
    rw [htr] at h1; cases h1
  · obtain ⟨R, hR, hu1, hvR⟩ := hcov u₁ v h1
    have hu2 : u₂ ∈ R.rows := mem_of_rectRowSig_eq heq hR hu1
    have htr : gridBiadj p q u₂ v = true := by
      simp [gridBiadj, (R.rows_even u₂ hu2).1, (R.rows_even u₂ hu2).2,
        (R.cols_odd v hvR).1, (R.cols_odd v hvR).2, R.complete u₂ hu2 v hvR]
    rw [htr] at h2; cases h2
  · rw [h1, h2] at hv; exact hv rfl

/-- Canonical duplicate-free list of all even-parity vertices in $G_{p,q}$. -/
def allEvenGridVerts (p q : Nat) : List GridVert :=
  ((List.range q).flatMap fun x => (List.range p).map fun y => (x, y)).filter isEvenVert

/-- Every element of `allEvenGridVerts p q` lies in $G_{p,q}$ and has `isEvenVert = true`. -/
theorem mem_allEvenGridVerts_iff (p q : Nat) (v : GridVert) :
    v ∈ allEvenGridVerts p q ↔ inGridVert p q v = true ∧ isEvenVert v = true := by
  simp only [allEvenGridVerts, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_range,
    inGridVert, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨x, hx, y, hy, rfl⟩, hev⟩; exact ⟨⟨hx, hy⟩, hev⟩
  · rintro ⟨⟨hx, hy⟩, hev⟩; refine ⟨⟨v.1, hx, v.2, hy, ?_⟩, hev⟩; rcases v with ⟨_, _⟩; rfl

/-- `allEvenGridVerts p q` is duplicate-free (`Nodup`). -/
theorem allEvenGridVerts_nodup (p q : Nat) : (allEvenGridVerts p q).Nodup := by
  have hnd_fm : ∀ xs : List Nat, xs.Nodup →
      (xs.flatMap fun x => (List.range p).map fun y => (x, y)).Nodup := fun xs hxs => by
    induction xs with
    | nil => simp
    | cons a t ih =>
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨nodup_map_of_injOn _ (fun y => (a, y)) List.nodup_range (fun _ _ _ _ h => (Prod.mk.inj h).2),
        ih (List.nodup_cons.mp hxs).2, fun u hu v hv heq => ?_⟩
      rw [List.mem_map] at hu; obtain ⟨_, _, rfl⟩ := hu
      rw [List.mem_flatMap] at hv; obtain ⟨b, hb, hv'⟩ := hv
      rw [List.mem_map] at hv'; obtain ⟨_, _, hb_eq⟩ := hv'
      have hfst := (Prod.mk.inj (heq ▸ hb_eq)).1
      exact (List.nodup_cons.mp hxs).1 (hfst ▸ hb)
  exact nodup_filter_list isEvenVert (hnd_fm (List.range q) List.nodup_range)

-- Number of even-parity vertices in column `x` of `G_{p,q}`.
private def colEvenCount (p x : Nat) : Nat :=
  ((List.range p).filter (fun y => isEvenVert (x, y))).length

-- Sum of even-parity counts across two consecutive columns equals `p`.
private theorem colEvenCount_pair (p x : Nat) : colEvenCount p x + colEvenCount p (x + 1) = p := by
  have heq : (List.range p).filter (fun y => isEvenVert (x + 1, y)) =
      (List.range p).filter (fun y => !isEvenVert (x, y)) := by
    apply List.filter_congr; intro y _
    rw [Bool.eq_iff_iff]
    simp only [Bool.not_eq_true', isEvenVert, decide_eq_true_eq, decide_eq_false_iff_not]
    omega
  rw [colEvenCount, colEvenCount, heq, filter_length_split, List.length_range]

-- Column `2 * m` has at least `p / 2` even-parity vertices.
private theorem colEvenCount_even_ge (p m : Nat) : p / 2 ≤ colEvenCount p (2 * m) := by
  have heq : (List.range p).filter (fun y => isEvenVert (2 * m, y)) =
      (List.range p).filter (fun y => decide (y % 2 = 0)) := by
    apply List.filter_congr; intro y _
    rw [Bool.eq_iff_iff]; simp only [isEvenVert, decide_eq_true_eq]; omega
  rw [colEvenCount, heq]; exact colEvenCount_even_ge_aux p
where
  colEvenCount_even_ge_aux : ∀ n : Nat, n / 2 ≤ ((List.range n).filter (fun y => decide (y % 2 = 0))).length
    | 0 => by simp
    | 1 => by simp
    | k + 2 => by
      have ih := colEvenCount_even_ge_aux k
      rw [List.range_succ, List.range_succ, List.filter_append, List.filter_append,
        List.length_append, List.length_append]
      simp only [List.filter_cons, List.filter_nil]
      by_cases hk : k % 2 = 0 <;> simp [hk, show (k + 1) % 2 = 0 ↔ k % 2 ≠ 0 by omega] <;> omega

/-- `allEvenGridVerts p q` contains at least `(p * q) / 2` vertices. -/
theorem allEvenGridVerts_length_ge (p q : Nat) :
    (p * q) / 2 ≤ (allEvenGridVerts p q).length := by
  have hfilter : ∀ (xs : List Nat),
      ((xs.flatMap fun x => (List.range p).map fun y => (x, y)).filter isEvenVert).length =
        listSum xs (colEvenCount p) := by
    intro xs; induction xs with
    | nil => rfl
    | cons x t ih =>
      simp only [List.flatMap_cons, List.filter_append, List.length_append, listSum_cons, ih]
      have hcol : (((List.range p).map fun y => (x, y)).filter isEvenVert).length = colEvenCount p x := by
        rw [colEvenCount]; induction List.range p with
        | nil => rfl
        | cons y r ihr =>
          simp only [List.map_cons, List.filter_cons]
          cases h : isEvenVert (x, y) <;> simp [ihr]
      omega
  rw [allEvenGridVerts, hfilter]; exact allEvenGridVerts_length_ge_aux p q
where
  allEvenGridVerts_length_ge_aux (p : Nat) : ∀ n, (p * n) / 2 ≤ listSum (List.range n) (colEvenCount p)
    | 0 => by simp [listSum]
    | 1 => by simpa [listSum] using colEvenCount_even_ge p 0
    | k + 2 => by
      have ih := allEvenGridVerts_length_ge_aux p k
      rw [listSum_range_succ, listSum_range_succ, Nat.add_assoc, colEvenCount_pair p k]
      have hmul : p * (k + 2) = p * k + 2 * p := by rw [Nat.mul_add, Nat.mul_comm p 2]
      rw [hmul]; omega

/-- In `G_{p,q}` with `2 ≤ p` and `3 ≤ q`, distinct even vertices have distinct rows in `gridBiadj`. -/
theorem allEvenGridVerts_distinct_biadj {p q : Nat} (hp : 2 ≤ p) (hq : 3 ≤ q)
    {u₁ u₂ : GridVert} (hu1 : u₁ ∈ allEvenGridVerts p q) (hu2 : u₂ ∈ allEvenGridVerts p q)
    (hne : u₁ ≠ u₂) : ∃ v, gridBiadj p q u₁ v ≠ gridBiadj p q u₂ v := by
  have mkDiff : ∀ {p1 p2 v : GridVert},
      inGridVert p q p1 = true → isEvenVert p1 = true →
      inGridVert p q v = true → gridAdj p1 v = true → gridAdj p2 v = false →
      gridBiadj p q p1 v ≠ gridBiadj p q p2 v := fun {p1 p2 v} hp1 he1 hv hadj1 hadj2 => by
    have hov : isEvenVert v = false := by
      have := gridAdj_flips_evenVert hadj1; cases h : isEvenVert v <;> simp_all
    have hT : gridBiadj p q p1 v = true := by simp [gridBiadj, hp1, he1, hv, hov, hadj1]
    have hF : gridBiadj p q p2 v = false := by simp [gridBiadj, hadj2]
    rw [hT, hF]; decide
  have hdiff : ∀ {a b : GridVert}, a ∈ allEvenGridVerts p q → b ∈ allEvenGridVerts p q →
      a.1 ≤ b.1 → a ≠ b → ∃ v, gridBiadj p q a v ≠ gridBiadj p q b v := by
    intro a b ha hb hxle hab
    obtain ⟨ha_in, ha_ev⟩ := (mem_allEvenGridVerts_iff p q a).mp ha
    obtain ⟨hb_in, hb_ev⟩ := (mem_allEvenGridVerts_iff p q b).mp hb
    have ha_in_b := ((mem_allEvenGridVerts_iff p q a).mp ha).1
    have hb_in_b := ((mem_allEvenGridVerts_iff p q b).mp hb).1
    simp only [inGridVert, decide_eq_true_eq] at ha_in hb_in
    by_cases hxeq : a.1 = b.1
    · have hyne : a.2 ≠ b.2 := fun hy => hab (Prod.ext hxeq hy)
      by_cases hright : a.1 + 1 < q
      · exact ⟨(a.1 + 1, a.2), mkDiff ha_in_b ha_ev
          (by simp [inGridVert, hright, ha_in.2]) (by simp [gridAdj]) (by simp [gridAdj]; omega)⟩
      · exact ⟨(a.1 - 1, a.2), mkDiff ha_in_b ha_ev
          (by simp [inGridVert]; omega) (by simp [gridAdj]; omega) (by simp [gridAdj]; omega)⟩
    · by_cases ha0 : 0 < a.1
      · exact ⟨(a.1 - 1, a.2), mkDiff ha_in_b ha_ev
          (by simp [inGridVert]; omega) (by simp [gridAdj]; omega) (by simp [gridAdj]; omega)⟩
      · by_cases hbr : b.1 + 1 < q
        · exact ⟨(b.1 + 1, b.2), fun h =>
            (mkDiff hb_in_b hb_ev
              (by simp [inGridVert, hbr, hb_in.2]) (by simp [gridAdj]) (by simp [gridAdj]; omega)) h.symm⟩
        · by_cases hb3 : 3 ≤ b.1
          · exact ⟨(b.1 - 1, b.2), fun h =>
              (mkDiff hb_in_b hb_ev
                (by simp [inGridVert]; omega) (by simp [gridAdj]; omega) (by simp [gridAdj]; omega)) h.symm⟩
          · by_cases hay : 0 < a.2
            · exact ⟨(0, a.2 - 1), mkDiff ha_in_b ha_ev
                (by simp [inGridVert]; omega) (by simp [gridAdj]; omega) (by simp [gridAdj]; omega)⟩
            · exact ⟨(0, 1), mkDiff ha_in_b ha_ev
                (by simp [inGridVert]; omega) (by simp [gridAdj]; omega) (by simp [gridAdj]; omega)⟩
  by_cases hle : u₁.1 ≤ u₂.1
  · exact hdiff hu1 hu2 hle hne
  · obtain ⟨v, hv⟩ := hdiff hu2 hu1 (by omega) hne.symm
    exact ⟨v, hv.symm⟩

/-- **Discrete `2^k` Communication / Boolean-Rank Bound:** any biclique cover of size `k` for
`G_{p,q}` (`2 ≤ p`, `3 ≤ q`) satisfies `(p * q) / 2 ≤ (allEvenGridVerts p q).length ≤ 2 ^ k`. -/
theorem biadj_distinct_rows_pow2_bound {p q k : Nat} (hp : 2 ≤ p) (hq : 3 ≤ q)
    (hcov : HasBicliqueCoverSize p q k) :
    (p * q) / 2 ≤ (allEvenGridVerts p q).length ∧ (allEvenGridVerts p q).length ≤ 2 ^ k := by
  obtain ⟨Rs, hlen, hrc⟩ := (adjRectCover_iff_bicliqueCover p q k).mpr hcov
  let S := (allEvenGridVerts p q).map (rectRowSig Rs)
  have hS_nd : S.Nodup := nodup_map_of_injOn _ (rectRowSig Rs) (allEvenGridVerts_nodup p q)
    fun u₁ hu1 u₂ hu2 heq => by
      by_cases hne : u₁ = u₂
      · exact hne
      · exact False.elim ((rowSig_ne_of_biadj_ne hrc (allEvenGridVerts_distinct_biadj hp hq hu1 hu2 hne)) heq)
  have hS_len : ∀ xs ∈ S, xs.length = Rs.length := fun xs hxs => by
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hxs; simp [rectRowSig]
  have hpow := distinct_boolLists_length_le_pow2 Rs.length S hS_nd hS_len
  have hmap_len : S.length = (allEvenGridVerts p q).length := List.length_map _
  have hk_pow : 2 ^ Rs.length ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hlen
  exact ⟨allEvenGridVerts_length_ge p q, by omega⟩

/-! ## Section 4: Cross-Domain Bridges (`Goldberg15WireGridCore` & `FMP82FullBasisFormulaCore`) -/

/-- Bounded unit-square `Dir.stepSq` steps and trichromatic `IsBrouwerSol` squares embed directly into
grid biclique covers of $G_{p,q}$ and $G_{N,N}$. -/
theorem goldberg15_wire_grid_biclique_bridge :
    (∀ {p q : Nat} {C : List (Biclique p q)} (_ : IsBicliqueCover p q C)
        {s t : Nat × Nat} {d : Dir},
      inGridVert p q s = true → inGridVert p q t = true →
      (d = .W → 1 ≤ s.1) → (d = .S → 1 ≤ s.2) → Dir.stepSq d s = t →
      ∃ K ∈ C, (s ∈ K.left ∧ t ∈ K.right) ∨ (t ∈ K.left ∧ s ∈ K.right)) ∧
    (∀ {N sx sy : Nat} (I : BrouwerInst N), IsBrouwerSol I sx sy = true →
      (MaxBiclique.c4 sx sy).inGrid N N = true ∧
      (MaxBiclique.c4 sx sy).coversEdge N N (.horiz sx sy) = true ∧
      (MaxBiclique.c4 sx sy).coversEdge N N (.horiz sx (sy + 1)) = true ∧
      (MaxBiclique.c4 sx sy).coversEdge N N (.vert sx sy) = true ∧
      (MaxBiclique.c4 sx sy).coversEdge N N (.vert (sx + 1) sy) = true) := by
  constructor
  · intro p q C hcov s t d hs ht hw hsd hstep
    have hadj : gridAdj s t = true := (gridAdj_iff_dirStep s t).mpr ⟨d, hw, hsd, hstep⟩
    obtain ⟨e, he_in, he_ep⟩ := GridEdge.exists_edge_of_adj hs ht hadj
    obtain ⟨K, hKC, hKcov⟩ := hcov e he_in
    refine ⟨K, hKC, ?_⟩
    simp only [Biclique.coversEdge, he_in, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at hKcov
    simp only [GridEdge.hasEndpoints, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at he_ep
    rcases he_ep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hKcov
    · exact hKcov.symm
  · intro N sx sy I hsol
    simp only [IsBrouwerSol, Bool.and_eq_true, decide_eq_true_eq] at hsol
    obtain ⟨hx, hy⟩ := hsol.1
    simp [MaxBiclique.inGrid, MaxBiclique.coversEdge, GridEdge.inGrid]; omega

/-- Every maximal grid biclique `b` covers at most `4` edges in $G_{p,q}$. -/
theorem maxBiclique_edgeCount_le_four (p q : Nat) (b : MaxBiclique) :
    b.edgeCount p q ≤ 4 := by
  rw [MaxBiclique.edgeCount]
  cases b with
  | c4 cx cy =>
    have h4 : ([GridEdge.horiz cx cy, .horiz cx (cy + 1), .vert cx cy, .vert (cx + 1) cy] :
        List GridEdge).length = 4 := rfl
    rw [← h4]
    refine filter_length_le_of_subset_nodup (allGridEdges_nodup p q) fun e _ hcov => ?_
    cases e <;> simp only [MaxBiclique.coversEdge, Bool.and_eq_true, decide_eq_true_eq] at hcov <;>
      simp <;> omega
  | star cx cy =>
    have h4 : ([GridEdge.horiz (cx - 1) cy, .horiz cx cy, .vert cx (cy - 1), .vert cx cy] :
        List GridEdge).length = 4 := rfl
    rw [← h4]
    refine filter_length_le_of_subset_nodup (allGridEdges_nodup p q) fun e _ hcov => ?_
    cases e with
    | horiz x y =>
      simp only [MaxBiclique.coversEdge, GridEdge.incident, GridEdge.endpoints, Bool.and_eq_true,
        Bool.or_eq_true, beq_iff_eq, Prod.mk.injEq] at hcov
      rcases hcov.2 with ⟨rfl, rfl⟩ | ⟨h1, rfl⟩
      · simp
      · simp; left; omega
    | vert x y =>
      simp only [MaxBiclique.coversEdge, GridEdge.incident, GridEdge.endpoints, Bool.and_eq_true,
        Bool.or_eq_true, beq_iff_eq, Prod.mk.injEq] at hcov
      rcases hcov.2 with ⟨rfl, rfl⟩ | ⟨rfl, h2⟩
      · simp
      · simp; left; omega

/-- `FMP82FullBasisFormulaCore` summation & `B_2` `OR_k` formula bridge for grid biclique covers. -/
theorem fmp82_formula_biclique_sum_bridge :
    (∀ {p q : Nat}, 1 ≤ p → 1 ≤ q → ∀ {C : List MaxBiclique},
      IsProperMaxCover p q C →
      2 * p * q - p - q ≤ listSum C (fun b => b.edgeCount p q) ∧
      listSum C (fun b => b.edgeCount p q) ≤ 4 * C.length) ∧
    (∀ {p q : Nat} (C : List (Biclique p q)),
      (orB2Form C.length).leafSize = C.length ∧
      (IsBicliqueCover p q C ↔
        ∀ e : GridEdge, e.inGrid p q = true →
          (orB2Form C.length).eval (fun j : Fin C.length => (C[j]'j.isLt).coversEdge e) = true)) := by
  constructor
  · intro p q hp hq C hC
    have hE := allGridEdges_length hp hq
    have hlb : (allGridEdges p q).length ≤ listSum C (fun b => b.edgeCount p q) := by
      have h1 : (allGridEdges p q).length = listSum (allGridEdges p q) (fun _ => 1) := by
        rw [listSum_congr (g := fun _ => 1) (fun _ _ => rfl), listSum_ones]
      have h2 : listSum (allGridEdges p q) (fun _ => 1) ≤
          listSum (allGridEdges p q) (fun e => listSum C (fun b => if b.coversEdge p q e then 1 else 0)) := by
        refine listSum_le_listSum fun e he => ?_
        have hein := (mem_allGridEdges_iff p q e).mp he
        obtain ⟨b, hb, hbc⟩ := hC.2.2 e hein
        rw [← length_filter_eq_listSum]
        exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hb, hbc⟩)
      have h3 : listSum (allGridEdges p q) (fun e => listSum C (fun b => if b.coversEdge p q e then 1 else 0)) =
          listSum C (fun b => b.edgeCount p q) := by
        rw [listSum_swap]
        exact listSum_congr fun b _ => (length_filter_eq_listSum (allGridEdges p q) (b.coversEdge p q)).symm
      omega
    have hub : listSum C (fun b => b.edgeCount p q) ≤ 4 * C.length := by
      have h4 := listSum_le_listSum (l := C) (f := fun b => b.edgeCount p q) (g := fun _ => 4)
        (fun b _ => maxBiclique_edgeCount_le_four p q b)
      have hc : ∀ l : List MaxBiclique, listSum l (fun _ => 4) = 4 * l.length := fun l => by
        induction l with
        | nil => simp [listSum]
        | cons _ t ih => simp [listSum_cons, ih]; omega
      rw [hc C] at h4; exact h4
    exact ⟨hE ▸ hlb, hub⟩
  · intro p q C
    refine ⟨leafSize_orB2Form C.length, ?_⟩
    have hev : ∀ e : GridEdge, (orB2Form C.length).eval
        (fun j : Fin C.length => (C[j]'j.isLt).coversEdge e) = true ↔
        ∃ K ∈ C, K.coversEdge e = true := fun e => by
      rw [eval_orB2Form, thFn, evalSym, thSpectrum, decide_eq_true_eq]
      constructor
      · intro hpos
        change 1 ≤ finCount (fun j : Fin C.length => (C[j]'j.isLt).coversEdge e) at hpos
        obtain ⟨j, hj⟩ := exists_of_finCount_pos _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hpos)
        exact ⟨C[j]'j.isLt, List.getElem_mem j.isLt, hj⟩
      · rintro ⟨K, hKC, hKcov⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hKC
        exact finCount_pos_of_mem (fun j : Fin C.length => (C[j]'j.isLt).coversEdge e)
          (i := ⟨i, hi⟩) hKcov
    constructor
    · intro hcov e he; exact (hev e).mpr (hcov e he)
    · intro hor e he; exact (hev e).mp (hor e he)

/-! ## Section 5: Small-Grid `decide` Witnesses & Negative Controls (`NC-GHM-1`, `NC-GHM-2`) -/

/-- Explicit 7-biclique witness cover of $G_{4,4}$ attaining `bc(G_{4,4}) = 7`. -/
def witnessCover4x4 : List MaxBiclique :=
  [.c4 2 0, .star 2 3, .star 1 0, .c4 0 2, .star 0 1, .star 3 2, .c4 1 1]

/-- Finite kernel check verifying `witnessCover4x4` covers all `24` edges of $G_{4,4}$. -/
theorem witnessCover4x4_covers_decide :
    ((allGridEdges 4 4).all fun e => witnessCover4x4.any fun b => b.coversEdge 4 4 e) = true := by
  decide

/-- Small-grid exact biclique covering numbers (`G_{1,4}`, `G_{2,5}`, `G_{3,3}`, `G_{4,4}`, `G_{4,5}`). -/
theorem smallGrid_exact_bc_witnesses :
    IsBicliqueCoveringNumber 1 4 2 ∧
    IsBicliqueCoveringNumber 2 5 4 ∧
    IsBicliqueCoveringNumber 3 3 4 ∧
    IsBicliqueCoveringNumber 4 4 7 ∧
    IsBicliqueCoveringNumber 4 5 10 := by
  have h14 : ghm19BicliqueNum 1 4 = 2 := by decide
  have h25 : ghm19BicliqueNum 2 5 = 4 := by decide
  have h33 : ghm19BicliqueNum 3 3 = 4 := by decide
  have h44 : ghm19BicliqueNum 4 4 = 7 := by decide
  have h45 : ghm19BicliqueNum 4 5 = 10 := by decide
  exact ⟨h14 ▸ theorem1_exact_bc (p := 1) (q := 4) (by omega) (by omega),
    h25 ▸ theorem1_exact_bc (p := 2) (q := 5) (by omega) (by omega),
    h33 ▸ theorem1_exact_bc (p := 3) (q := 3) (by omega) (by omega),
    h44 ▸ theorem1_exact_bc (p := 4) (q := 4) (by omega) (by omega),
    h45 ▸ theorem1_exact_bc (p := 4) (q := 5) (by omega) (by omega)⟩

/-- **Negative Control `NC-GHM-1`:** `bc(G_{4,6}) = 12` (no 11-biclique cover exists since `5 ≠ 3k + 2l`). -/
theorem nc_ghm_1_g4_6_no_11_cover :
    IsBicliqueCoveringNumber 4 6 12 ∧ ¬ HasBicliqueCoverSize 4 6 11 := by
  have hnum : ghm19BicliqueNum 4 6 = 12 := by decide
  have hbc := hnum ▸ theorem1_exact_bc (p := 4) (q := 6) (by omega) (by omega)
  exact ⟨hbc, fun h11 => by have := hbc.2 11 h11; omega⟩

/-- **Negative Control `NC-GHM-2`:** sharp Frobenius threshold at `G_{4,11}` (`bc = 22`, no `21`-cover). -/
theorem nc_ghm_2_g4_11_sharp_threshold :
    IsBicliqueCoveringNumber 4 11 22 ∧ ¬ HasBicliqueCoverSize 4 11 21 ∧
    IsBicliqueCoveringNumber 4 12 23 := by
  have h11 : ghm19BicliqueNum 4 11 = 22 := by decide
  have h12 : ghm19BicliqueNum 4 12 = 23 := by decide
  have hbc11 := h11 ▸ theorem1_exact_bc (p := 4) (q := 11) (by omega) (by omega)
  have hbc12 := h12 ▸ theorem1_exact_bc (p := 4) (q := 12) (by omega) (by omega)
  exact ⟨hbc11, fun hc => by have := hbc11.2 21 hc; omega, hbc12⟩

/-! ## Section 6: Master Guo–Huynh–Macchia (2019) Attestation Package -/

/-- Master Prop-valued attestation bundling every core lemma, boundary theorem, exact formula,
cross-domain bridge, and negative control of Guo, Huynh, and Macchia (2019). -/
structure GuoHuynhMacchia19Package : Prop where
  -- Lemma 2: checkerboard upper bound `bc(G_{p,q}) ≤ (p * q) / 2`.
  lemma2_ub : type_of% @lemma2_upper_bound
  -- Lemma 3: independent edge set `S(G_{p,q})` lower bound.
  lemma3_lb : type_of% @lemma3_lower_bound
  -- Base case `p = 1`: `bc(G_{1,q}) = q / 2`.
  thm1_p_eq_1 : type_of% @theorem1_p_eq_one
  -- Base case `p = 2`: `bc(G_{2,q}) = q - 1`.
  thm1_p_eq_2 : type_of% @theorem1_p_eq_two
  -- Lemma 4: diagonal-glued explicit construction attaining `(p * q) / 2 - 1`.
  lemma4_exact : type_of% @lemma4_exact_bc
  -- Lemma 5: minimal-cover classification for `C_4` boundary and `K_{1,3}`/`K_{1,4}` stars.
  lemma5_min_cover : type_of% @lemma5Props_of_pq_half_minus_one
  -- Claim 7: four-side `true`-run cut equation `sum_side_trueRuns_eq`.
  claim7_runs : type_of% @sum_side_trueRuns_eq
  -- Claims 8–9: bottom and top internal gap cone width bounds.
  claim8_9_bot : type_of% @botGap_width_bound
  -- Claims 8–9 symmetric top-gap width bound.
  claim8_9_top : type_of% @topGap_width_bound
  -- Claim 10: staircase cone-disjointness and non-horizontal extra multiplicity invariants.
  claim10_decomp : type_of% @claim10_staircase_decomposition
  -- Left-bottom boundary margin equality and opposite-side margin sum invariant.
  claim10_margins : type_of% @margins_sum_eq
  -- Double-staircase cone-width dichotomy (`wB + wT ∈ {2(p-2), 2(p-2)+4}`).
  claim10_dichotomy : type_of% @doubleStaircase_width_dichotomy
  -- Claim 11: arithmetic Frobenius decomposition `q - 1 = k*(p - 1) + 2*l` (`l < k`).
  claim11_arith : type_of% @claim11_arithmetic_decomposition
  -- Lemma 6: necessity of Frobenius reduction when `bc(G_{p,q}) = p*q/2 - 1`.
  lemma6_nec : type_of% @lemma6_necessary_even_grid
  -- Theorem 1: exact closed-form `bc(G_{p,q})` for all `1 ≤ p ≤ q`.
  theorem1_exact : type_of% @theorem1_exact_bc
  -- Theorem 1 symmetric extension for arbitrary `1 ≤ p, 1 ≤ q`.
  theorem1_symm : type_of% @theorem1_all_dims
  -- Exact Frobenius threshold `q ≥ p*(p - 1)` and sharp sub-threshold `p*(p - 1) - 1`.
  frobenius_thresh : type_of% @theorem1_frobenius_threshold
  -- Boolean bipartite adjacency-matrix `1`-rectangle cover equivalence.
  adj_rect_equiv : type_of% @adjRectCover_iff_bicliqueCover
  -- Discrete `2^k` row-signature lower bound (pure `Nat` induction).
  pow2_rank_bound : type_of% @biadj_distinct_rows_pow2_bound
  -- Cross-domain bridge to `Goldberg15WireGridCore` steps and `IsBrouwerSol` squares.
  goldberg15_bridge : type_of% @goldberg15_wire_grid_biclique_bridge
  -- Cross-domain bridge to `FMP82FullBasisFormulaCore` sums and `orB2Form`.
  fmp82_bridge : type_of% @fmp82_formula_biclique_sum_bridge
  -- Parity formula exact lower bound witness from `FMP82FullBasisFormulaCore`.
  fmp82_parity_ref : type_of% @parity_exact_b2_size
  -- Explicit `decide` small-grid exact covering numbers.
  small_witnesses : type_of% @smallGrid_exact_bc_witnesses
  -- Finite kernel edge coverage of `witnessCover4x4`.
  witness_4x4_cov : type_of% @witnessCover4x4_covers_decide
  -- Negative control `NC-GHM-1`: `G_{4,6}` has no 11-biclique cover.
  nc_ghm_1 : ¬ HasBicliqueCoverSize 4 6 11
  -- Negative control `NC-GHM-2`: sharp Frobenius threshold at `G_{4,11}`.
  nc_ghm_2 : ¬ HasBicliqueCoverSize 4 11 21

/-- Master Guo–Huynh–Macchia (2019) formalization certificate theorem. -/
theorem guoHuynhMacchia19_grid_biclique_atlas : GuoHuynhMacchia19Package where
  lemma2_ub := @lemma2_upper_bound
  lemma3_lb := @lemma3_lower_bound
  thm1_p_eq_1 := @theorem1_p_eq_one
  thm1_p_eq_2 := @theorem1_p_eq_two
  lemma4_exact := @lemma4_exact_bc
  lemma5_min_cover := @lemma5Props_of_pq_half_minus_one
  claim7_runs := @sum_side_trueRuns_eq
  claim8_9_bot := @botGap_width_bound
  claim8_9_top := @topGap_width_bound
  claim10_decomp := @claim10_staircase_decomposition
  claim10_margins := @margins_sum_eq
  claim10_dichotomy := @doubleStaircase_width_dichotomy
  claim11_arith := @claim11_arithmetic_decomposition
  lemma6_nec := @lemma6_necessary_even_grid
  theorem1_exact := @theorem1_exact_bc
  theorem1_symm := @theorem1_all_dims
  frobenius_thresh := @theorem1_frobenius_threshold
  adj_rect_equiv := @adjRectCover_iff_bicliqueCover
  pow2_rank_bound := @biadj_distinct_rows_pow2_bound
  goldberg15_bridge := @goldberg15_wire_grid_biclique_bridge
  fmp82_bridge := @fmp82_formula_biclique_sum_bridge
  fmp82_parity_ref := @parity_exact_b2_size
  small_witnesses := @smallGrid_exact_bc_witnesses
  witness_4x4_cov := @witnessCover4x4_covers_decide
  nc_ghm_1 := nc_ghm_1_g4_6_no_11_cover.2
  nc_ghm_2 := nc_ghm_2_g4_11_sharp_threshold.2.1

end PNP.GuoHuynhMacchia19GridBicliqueAtlas
