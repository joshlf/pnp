/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.LLSZ21LaminarUncrossingCutDimCore
import PNP.LLSZ21NearMinCutPhaseTransitionCore
import PNP.LLSZ21TreeFlowAndMergeTightnessCore
import PNP.LLSZ21DirectUnionAndSeparationCore
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Logic.Relation

/-!
# LLSZ '21 Module 2C: Inductive Merge Tightness (`Theorem 36`) & Section 6.4 Counterexample

This module completes Section 6 of Troy Lee, Tongyang Li, Miklos Santha, and Shengyu Zhang,
*On the Cut Dimension of a Graph*, 36th Computational Complexity Conference (CCC 2021),
LIPIcs Vol. 200, Art. 15, pp. 15:1–15:35 (`https://doi.org/10.4230/LIPIcs.CCC.2021.15`;
arXiv:2011.05085, `https://doi.org/10.48550/arXiv.2011.05085`):

1. **Inductive Merge Tightness (`Section 1`, `Theorem 36`):**
   - Constructs the complete weighted graph family `mergeTightGraph F n hn` (`G(2) = K₂`,
     `G(3) = halfK3`, `G(n) = merGraph G(n - 1) halfK3`), proving every `G(n)` is complete, has
     `minCutWeight = 1`, has every star cut a mincut, and achieves `cutDim G(n) = 2 * n - 3`.
2. **Necessity of Connectedness (`Section 2`, `Section 6.4` Counterexample):**
   - Formalizes the exact 8-vertex, 12-edge weighted graph `fig1Graph` and its 5-vertex separation
     `fig2Graph = sepLeft fig1Graph = sepRight fig1Graph`, proving `minCutWeight fig1Graph = 4`,
     crosslessness and non-connectedness of `Z = leftShore 4 4 = {0,1,2,3}`, `cutDim fig2Graph = 7`,
     and `cutDim fig1Graph = 11 < 7 + 7 - 1 = 13`.

## References

- Troy Lee, Tongyang Li, Miklos Santha, and Shengyu Zhang (2021), *On the Cut Dimension of a
  Graph*, *36th CCC*, LIPIcs Vol. 200, Art. 15, pp. 15:1–15:35,
  `https://doi.org/10.4230/LIPIcs.CCC.2021.15`; arXiv:2011.05085,
  `https://doi.org/10.48550/arXiv.2011.05085`.
-/

set_option autoImplicit false

namespace PNP.LLSZ21SepMergeAndCounterexampleCore

open scoped BigOperators
open PNP.LLSZ21LaminarUncrossingCutDimCore
open PNP.LLSZ21NearMinCutPhaseTransitionCore
open PNP.LLSZ21TreeFlowAndMergeTightnessCore
open PNP.LLSZ21DirectUnionAndSeparationCore

/-! ## Section 1: Inductive Merge Tightness (`Theorem 36`) -/

/-- Complete 3-vertex graph `K₃` with uniform edge weight `1 / 2` (`minCutWeight = 1`, `cutDim = 3`). -/
def halfK3 (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F] : WeightedGraph 3 F where
  w _ := (2 : F)⁻¹
  w_nonneg _ := by positivity

/-- Inductive merge-tight graph family `G(n)` (`Theorem 36`): `G(2)` is a single unit-weight edge,
`G(3)` is `halfK3`, and for `n ≥ 4`, `G(n) = merGraph G(n - 1) (halfK3 F)`. -/
def mergeTightGraph (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    (n : ℕ) → 2 ≤ n → WeightedGraph n F
  | 0, h => absurd h (by omega)
  | 1, h => absurd h (by omega)
  | 2, _ => completeSimpleGraph 2 F
  | 3, _ => halfK3 F
  | m + 4, _ =>
      have hcast : (m + 2) + 2 = m + 4 := by omega
      hcast ▸ merGraph (mergeTightGraph F (m + 3) (by omega)) (halfK3 F)

/-- Properties of `halfK3`: complete, `minCutWeight = 1`, every star cut has weight `1`, and
`cutDim = 3`. -/
theorem halfK3_props (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    IsCompleteWeighted (halfK3 F) ∧
      minCutWeight (halfK3 F) (by omega) = 1 ∧
      (∀ v : Fin 3, cutWeight (halfK3 F) {v} = 1) ∧
      cutDim (halfK3 F) (by omega) = 3 := by
  have hcomp : IsCompleteWeighted (halfK3 F) := fun _ => by dsimp [halfK3]; positivity
  have h2ne : (2 : F) ≠ 0 := by norm_num
  have hwt : ∀ X : Finset (Fin 3),
      cutWeight (halfK3 F) X = (2 : F)⁻¹ * cutWeight (completeSimpleGraph 3 F) X := by
    intro X
    unfold cutWeight
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    dsimp only [halfK3, completeSimpleGraph]
    split_ifs <;> simp
  have hmc : minCutWeight (halfK3 F) (by omega) = 1 := by
    apply le_antisymm
    · calc minCutWeight (halfK3 F) (by omega)
          ≤ cutWeight (halfK3 F) {⟨0, by omega⟩} :=
            minCutWeight_le _ _ (isNontrivialCut_singleton (by omega) ⟨0, by omega⟩)
        _ = (2 : F)⁻¹ * cutWeight (completeSimpleGraph 3 F) {⟨0, by omega⟩} := hwt _
        _ = (2 : F)⁻¹ * 2 := by
            rw [cutWeight_completeSimpleGraph]
            have hc : (Finset.univ \ ({(0 : Fin 3)} : Finset (Fin 3))).card = 2 := by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
                Fintype.card_fin, Finset.card_singleton]
            change (2 : F)⁻¹ * (({(0 : Fin 3)} : Finset (Fin 3)).card *
              (Finset.univ \ ({(0 : Fin 3)} : Finset (Fin 3))).card : F) = (2 : F)⁻¹ * 2
            rw [Finset.card_singleton, hc]; norm_num
        _ = 1 := by field_simp [h2ne]
    · obtain ⟨X, hX, hXw⟩ := exists_minCut (halfK3 F) (by omega)
      rw [← hXw, hwt X]
      have hge := minCutWeight_le (completeSimpleGraph 3 F) (by omega) hX
      rw [minCutWeight_completeSimpleGraph (F := F) (by omega)] at hge
      have h2ge : (2 : F) ≤ cutWeight (completeSimpleGraph 3 F) X := by simpa using hge
      have hmul := mul_le_mul_of_nonneg_left h2ge (by positivity : (0 : F) ≤ (2 : F)⁻¹)
      have hc : (2 : F)⁻¹ * 2 = 1 := by field_simp [h2ne]
      linarith
  have hstar : ∀ v : Fin 3, cutWeight (halfK3 F) {v} = 1 := by
    intro v
    rw [hwt {v}, cutWeight_completeSimpleGraph]
    have hc : (Finset.univ \ ({v} : Finset (Fin 3))).card = 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_singleton]
    rw [Finset.card_singleton, hc]
    push_cast; field_simp [h2ne]
  have hdim : cutDim (halfK3 F) (by omega) = 3 := by
    apply le_antisymm (theorem1_cutDim_le (halfK3 F) (by omega))
    -- The 3 star cuts `{0}`, `{1}`, `{2}` are mincuts of `halfK3 F` and linearly independent.
    have hli : LinearIndependent F (fun v : Fin 3 => cutEdgeVec (halfK3 F) {v}) := by
      rw [Fintype.linearIndependent_iff]
      intro α hsum
      have h01 := congrFun hsum ⟨(0, 1), by decide⟩
      have h02 := congrFun hsum ⟨(0, 2), by decide⟩
      have h12 := congrFun hsum ⟨(1, 2), by decide⟩
      simp only [Finset.sum_apply, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        cutEdgeVec_eq_cutSlotVec_of_complete hcomp, cutSlotVec, edgeCrosses,
        Finset.mem_singleton, Fin.ext_iff] at h01 h02 h12
      norm_num at h01 h02 h12
      have ha0 : α 0 = 0 := by linarith
      have ha1 : α 1 = 0 := by linarith
      have ha2 : α 2 = 0 := by linarith
      intro v; fin_cases v
      · exact ha0
      · exact ha1
      · exact ha2
    have hspan_le : Submodule.span F (Set.range fun v : Fin 3 => cutEdgeVec (halfK3 F) {v}) ≤
        minCutSpan (halfK3 F) (by omega) := by
      rw [Submodule.span_le]; rintro _ ⟨v, rfl⟩
      exact Submodule.subset_span (Finset.mem_image.mpr ⟨{v}, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, isNontrivialCut_singleton (by omega) v, by rw [hstar v, hmc]⟩, rfl⟩)
    have hfr := finrank_span_eq_card hli
    rw [Fintype.card_fin] at hfr
    exact hfr.symm.le.trans (Submodule.finrank_mono hspan_le)
  exact ⟨hcomp, hmc, hstar, hdim⟩

/-- **Theorem 36 (Inductive Merge Tightness Construction, `theorem36_inductive_merge_tightness`):**
For every `n ≥ 2` and every linearly ordered field `F`, `G = mergeTightGraph F n hn` is a
complete weighted graph with `minCutWeight G hn = 1`, every star cut a mincut (`w(∆({v})) = 1`),
and `cutDim G hn = 2 * n - 3`. -/
theorem theorem36_inductive_merge_tightness {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] :
    ∀ (n : ℕ) (hn : 2 ≤ n),
      let G := mergeTightGraph F n hn
      IsCompleteWeighted G ∧
        minCutWeight G hn = 1 ∧
        (∀ v : Fin n, cutWeight G {v} = 1) ∧
        cutDim G hn = 2 * n - 3
  | 0, h => absurd h (by omega)
  | 1, h => absurd h (by omega)
  | 2, hn => by
      dsimp only [mergeTightGraph]
      have hcomp := (completeSimpleGraph_props 2 F).2
      have hmc : minCutWeight (completeSimpleGraph 2 F) hn = 1 := by
        simpa using minCutWeight_completeSimpleGraph (F := F) (n := 2) hn
      have hstar : ∀ v : Fin 2, cutWeight (completeSimpleGraph 2 F) {v} = 1 := by
        intro v; rw [cutWeight_completeSimpleGraph]
        have hc : (Finset.univ \ ({v} : Finset (Fin 2))).card = 1 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
            Finset.card_singleton]
        rw [Finset.card_singleton, hc]; norm_num
      have hdim : cutDim (completeSimpleGraph 2 F) hn = 1 := by
        apply le_antisymm (theorem1_cutDim_le _ hn)
        have hne : cutEdgeVec (completeSimpleGraph 2 F) {0} ≠ 0 := by
          intro h0; have hv := congrFun h0 ⟨(0, 1), by decide⟩
          simp [cutEdgeVec, completeSimpleGraph, edgeCrosses] at hv
        have hmem : cutEdgeVec (completeSimpleGraph 2 F) {0} ∈
            minCutSpan (completeSimpleGraph 2 F) hn :=
          Submodule.subset_span (Finset.mem_image.mpr ⟨{0}, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, isNontrivialCut_singleton hn _, by rw [hstar, hmc]⟩, rfl⟩)
        have hpos : 0 < cutDim (completeSimpleGraph 2 F) hn :=
          Module.finrank_pos_iff_exists_ne_zero.mpr
            ⟨⟨_, hmem⟩, fun h => hne (congrArg Subtype.val h)⟩
        omega
      exact ⟨hcomp, hmc, hstar, hdim⟩
  | 3, _ => halfK3_props F
  | m + 4, _ => by
      have ih := theorem36_inductive_merge_tightness (F := F) (m + 3) (by omega)
      have hk3 := halfK3_props F
      let G₀ := mergeTightGraph F (m + 3) (by omega)
      let G₁ := halfK3 F
      let G := merGraph G₀ G₁
      -- Note `G` has type `WeightedGraph ((m + 2) + 2) F`, definitionally equal to `mergeTightGraph F (m + 4) _`.
      have hclaim8 := claim8_sep_mer_inverse G₀ G₁ (ih.2.2.1 (Fin.last (m + 2))) (hk3.2.2.1 (Fin.last 2))
      have hcomp : IsCompleteWeighted G := by
        intro e
        dsimp only [G, merGraph]
        split_ifs
        · exact ih.1 _
        · exact hk3.1 _
        · exact mul_pos (ih.1 _) (hk3.1 _)
      -- Every cut crossing `leftShore (m + 2) 2` has weight `> 1`!
      have hcross_gt1 : ∀ X : Finset (Fin ((m + 2) + 2)),
          SetsCross X (leftShore (m + 2) 2) → (1 : F) < cutWeight G X := by
        intro X hcr
        let t : Fin ((m + 2) + 2) := ⟨m + 2, by omega⟩
        let u : Fin ((m + 2) + 2) := ⟨m + 3, by omega⟩
        let e_tu : EdgeSlot ((m + 2) + 2) := mkEdge t u (by intro h; simp [t, u, Fin.ext_iff] at h)
        -- Since `X` crosses `leftShore`, `X` splits `rightShore = {t, u}`, so `{t, u}` crosses `X`.
        have htu_cross : edgeCrosses X e_tu := by
          dsimp only [e_tu]
          rw [edgeCrosses_mkEdge]
          intro heq
          by_cases ht : t ∈ X
          · have hu : u ∈ X := heq.mp ht
            obtain ⟨z, hz⟩ := hcr.2
            have hz1 := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hz).1).2
            have hz2 := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hz).2).2
            simp only [leftShore, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hz2
            have hz_tu : z = t ∨ z = u := by
              have := z.isLt; simp only [t, u, Fin.ext_iff]; omega
            rcases hz_tu with rfl | rfl <;> contradiction
          · have hu : u ∉ X := fun h => ht (heq.mpr h)
            obtain ⟨z, hz⟩ := hcr.1.2.1
            have hz1 := (Finset.mem_sdiff.mp hz).1
            have hz2 := (Finset.mem_sdiff.mp hz).2
            simp only [leftShore, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hz2
            have hz_tu : z = t ∨ z = u := by
              have := z.isLt; simp only [t, u, Fin.ext_iff]; omega
            rcases hz_tu with rfl | rfl <;> contradiction
        -- Also `X` splits `leftShore`, so some edge inside `leftShore` crosses `X` with weight `> 0`.
        obtain ⟨a, ha⟩ := hcr.1.1
        obtain ⟨b, hb⟩ := hcr.1.2.2
        have haX : a ∈ X := (Finset.mem_inter.mp ha).1
        have haL : a.val < m + 2 := (Finset.mem_filter.mp (Finset.mem_inter.mp ha).2).2
        have hbL : b.val < m + 2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb).1).2
        have hbX : b ∉ X := (Finset.mem_sdiff.mp hb).2
        have hab : a ≠ b := fun h => hbX (h ▸ haX)
        let e_ab : EdgeSlot ((m + 2) + 2) := mkEdge a b hab
        -- For every `y : Fin (m + 2)`, one of `{y, t}` or `{y, u}` crosses `X` with weight `(1/2) * G₀.w(y, last)`.
        let crossOf : Fin (m + 2) → EdgeSlot ((m + 2) + 2) := fun y =>
          let yv : Fin ((m + 2) + 2) := ⟨y.val, by omega⟩
          if (yv ∈ X) ≠ (t ∈ X) then
            ⟨(yv, t), by show y.val < m + 2; exact y.isLt⟩
          else
            ⟨(yv, u), by show y.val < m + 3; have := y.isLt; omega⟩
        have hcrossOf_inj : Function.Injective crossOf := by
          intro y₁ y₂ heq
          have hv := congrArg (fun e : EdgeSlot ((m + 2) + 2) => e.val.1.val) heq
          dsimp only [crossOf] at hv
          split_ifs at hv <;> exact Fin.ext hv
        let S_bnd := (Finset.univ : Finset (Fin (m + 2))).image crossOf
        have hne_ab_tu : e_ab ≠ e_tu := by
          intro h
          rcases (mkEdge_eq_iff _ _).mp h with ⟨h1, _⟩ | ⟨h1, _⟩
          · have := congrArg Fin.val h1; dsimp [t] at this; omega
          · have := congrArg Fin.val h1; dsimp [u] at this; omega
        have hab_not_S : e_ab ∉ S_bnd := by
          simp only [S_bnd, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
          intro y heq
          have h2 : e_ab.val.2.val < m + 2 := by
            unfold e_ab mkEdge; split_ifs <;> dsimp <;> assumption
          have h2' := congrArg (fun e : EdgeSlot ((m + 2) + 2) => e.val.2.val) heq
          dsimp only [crossOf] at h2'
          split_ifs at h2' <;> dsimp [t, u] at h2' <;> omega
        have htu_not_S : e_tu ∉ S_bnd := by
          simp only [S_bnd, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
          intro y heq
          have h1 : m + 2 ≤ e_tu.val.1.val := by
            unfold e_tu mkEdge; split_ifs <;> dsimp [t, u] <;> omega
          have h1' := congrArg (fun e : EdgeSlot ((m + 2) + 2) => e.val.1.val) heq
          dsimp only [crossOf] at h1'
          split_ifs at h1' <;> dsimp at h1' <;> omega
        have hsum_le :
            (if edgeCrosses X e_ab then G.w e_ab else 0) +
            (if edgeCrosses X e_tu then G.w e_tu else 0) +
            (∑ e ∈ S_bnd, if edgeCrosses X e then G.w e else 0) ≤ cutWeight G X := by
          unfold cutWeight
          have hle := Finset.sum_le_univ_sum_of_nonneg (s := insert e_ab (insert e_tu S_bnd))
            (f := fun e => if edgeCrosses X e then G.w e else 0)
            (fun e => by split_ifs; exact G.w_nonneg e; exact le_rfl)
          rw [Finset.sum_insert (by simp [hne_ab_tu, hab_not_S]),
            Finset.sum_insert htu_not_S] at hle
          linarith
        have hcr_ab : edgeCrosses X e_ab := by rw [edgeCrosses_mkEdge]; simp [haX, hbX]
        have hw_ab : 0 < G.w e_ab := hcomp e_ab
        have hw_tu : G.w e_tu = (2 : F)⁻¹ := by
          have heq_tu : e_tu = ⟨(t, u), by show m + 2 < m + 3; omega⟩ := by
            unfold e_tu mkEdge; simp [t, u]
          rw [heq_tu]; dsimp only [G, merGraph, t, u]
          have h1 : ¬(m + 3 < m + 2) := by omega
          have h2 : m + 2 ≤ m + 2 := le_rfl
          simp only [h1, h2, ↓reduceDIte]; rfl
        have hsum_S : (∑ e ∈ S_bnd, if edgeCrosses X e then G.w e else 0) = (2 : F)⁻¹ := by
          rw [Finset.sum_image (fun a _ b _ h => hcrossOf_inj h)]
          have hterm : ∀ y : Fin (m + 2),
              (if edgeCrosses X (crossOf y) then G.w (crossOf y) else 0) =
                (2 : F)⁻¹ * G₀.w ⟨(y.castSucc, Fin.last (m + 2)), Fin.castSucc_lt_last y⟩ := by
            intro y
            dsimp only [crossOf]
            split_ifs with hc hcr1 hcr2
            · dsimp only [G, merGraph, t]
              have h1 : ¬(m + 2 < m + 2) := by omega
              have h2 : ¬(m + 2 ≤ y.val) := by have := y.isLt; omega
              simp only [h1, h2, ↓reduceDIte, G₁, halfK3]
              rw [mul_comm]; rfl
            · exact absurd hc hcr1
            · dsimp only [G, merGraph, u]
              have h1 : ¬(m + 3 < m + 2) := by omega
              have h2 : ¬(m + 2 ≤ y.val) := by have := y.isLt; omega
              simp only [h1, h2, ↓reduceDIte, G₁, halfK3]
              rw [mul_comm]; rfl
            · exfalso; apply hcr2
              have htu' : (t ∈ X) ≠ (u ∈ X) := (edgeCrosses_mkEdge X _).mp htu_cross
              unfold edgeCrosses; dsimp only
              push Not at hc
              rw [hc]; exact htu'
          have hG0_last : cutWeight G₀ {Fin.last (m + 2)} = 1 := ih.2.2.1 (Fin.last (m + 2))
          simp_rw [hterm, ← Finset.mul_sum, ← cutWeight_last_singleton G₀, hG0_last, mul_one]
        simp only [hcr_ab, htu_cross, ↓reduceIte, hw_tu, hsum_S] at hsum_le
        have h2ne : (2 : F) ≠ 0 := by norm_num
        have hhalf : (2 : F)⁻¹ + (2 : F)⁻¹ = 1 := by field_simp [h2ne]; ring
        linarith
      -- Therefore `minCutWeight G = 1`, `leftShore` is crossless, and all star cuts have weight `1`.
      have hmc1 : minCutWeight G (by omega) = 1 := by
        apply le_antisymm
        · rw [← hclaim8.1]
          refine minCutWeight_le G (by omega) ⟨⟨⟨0, by omega⟩, by simp [leftShore]⟩, fun heq => ?_⟩
          have hm : (⟨m + 2, by omega⟩ : Fin ((m + 2) + 2)) ∈ leftShore (m + 2) 2 := by
            rw [heq]; exact Finset.mem_univ _
          exact (by omega : ¬(m + 2 < m + 2)) (Finset.mem_filter.mp hm).2
        · obtain ⟨X, hX, hXw⟩ := exists_minCut G (by omega)
          rw [← hXw]
          by_cases hcr : SetsCross X (leftShore (m + 2) 2)
          · exact le_of_lt (hcross_gt1 X hcr)
          · -- Since `X` does not cross `leftShore`, either `X` or `Xᶜ` is contained in `leftShore` or `rightShore`,
            -- so `cutWeight G X` equals a nontrivial cut weight in `G₀` or `G₁` (hence `≥ 1`).
            have hcases : X ⊆ leftShore (m + 2) 2 ∨ leftShore (m + 2) 2 ⊆ X ∨
                X ⊆ rightShore (m + 2) 2 ∨ rightShore (m + 2) 2 ⊆ X := by
              rw [rightShore_eq_sdiff_leftShore]
              by_contra hnone; push Not at hnone
              obtain ⟨h1, h2, h3, h4⟩ := hnone
              have hXI : (X ∩ leftShore (m + 2) 2).Nonempty := by
                by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
                apply h3; intro a ha; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, fun haZ => by
                  have : a ∈ X ∩ leftShore (m + 2) 2 := Finset.mem_inter.mpr ⟨ha, haZ⟩
                  rw [he] at this; simp at this⟩
              have hcI : ((Finset.univ \ X) ∩ (Finset.univ \ leftShore (m + 2) 2)).Nonempty := by
                obtain ⟨a, ha⟩ := Finset.sdiff_nonempty.mpr h4
                exact ⟨a, Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr
                  ⟨Finset.mem_univ a, (Finset.mem_sdiff.mp ha).2⟩, (Finset.mem_sdiff.mp ha).1⟩⟩
              exact hcr ⟨⟨hXI, Finset.sdiff_nonempty.mpr h1, Finset.sdiff_nonempty.mpr h2⟩, hcI⟩
            have hge1_L : ∀ Y : Finset (Fin ((m + 2) + 2)), IsNontrivialCut ((m + 2) + 2) Y →
                Y ⊆ leftShore (m + 2) 2 → 1 ≤ cutWeight G Y := by
              intro Y hY hYsub
              let A : Finset (Fin (m + 3)) := Finset.univ.filter fun a =>
                ∃ h : a.val < m + 2, (⟨a.val, by omega⟩ : Fin ((m + 2) + 2)) ∈ Y
              have hAnl : Fin.last (m + 2) ∉ A := by
                simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
                intro hlt; dsimp at hlt; omega
              have hYeq : sepEmbedLeft (m + 2) 2 A = Y := by
                ext x; simp only [sepEmbedLeft, A, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨fun ⟨_, _, hx⟩ => hx, fun hx => let h := (Finset.mem_filter.mp (hYsub hx)).2; ⟨h, h, hx⟩⟩
              have hAnt : IsNontrivialCut (m + 3) A := by
                obtain ⟨x, hx⟩ := hY.1
                have hlt := (Finset.mem_filter.mp (hYsub hx)).2
                exact ⟨⟨⟨x.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hx⟩⟩,
                  fun heq => hAnl (heq ▸ Finset.mem_univ _)⟩
              rw [← hYeq, ← cutWeight_sepLeft_eq G hAnl, hclaim8.2.1, ← ih.2.1]
              exact minCutWeight_le G₀ (by omega) hAnt
            have hge1_R : ∀ Y : Finset (Fin ((m + 2) + 2)), IsNontrivialCut ((m + 2) + 2) Y →
                Y ⊆ rightShore (m + 2) 2 → 1 ≤ cutWeight G Y := by
              intro Y hY hYsub
              let B : Finset (Fin 3) := Finset.univ.filter fun b =>
                ∃ h : b.val < 2, (⟨(m + 2) + b.val, by omega⟩ : Fin ((m + 2) + 2)) ∈ Y
              have hBnl : Fin.last 2 ∉ B := by
                simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
                intro hlt; dsimp at hlt; omega
              have hYeq : sepEmbedRight (m + 2) 2 B = Y := by
                ext x; simp only [sepEmbedRight, B, Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨hge, _, hx⟩
                  have heq : (⟨(m + 2) + (x.val - (m + 2)), by have := x.isLt; omega⟩ : Fin ((m + 2) + 2)) = x :=
                    Fin.ext (by dsimp; omega)
                  rwa [heq] at hx
                · intro hx
                  have hge := (Finset.mem_filter.mp (hYsub hx)).2
                  refine ⟨hge, by have := x.isLt; omega, ?_⟩
                  have heq : (⟨(m + 2) + (x.val - (m + 2)), by have := x.isLt; omega⟩ : Fin ((m + 2) + 2)) = x :=
                    Fin.ext (by dsimp; omega)
                  rwa [heq]
              have hBnt : IsNontrivialCut 3 B := by
                obtain ⟨x, hx⟩ := hY.1
                have hge := (Finset.mem_filter.mp (hYsub hx)).2
                refine ⟨⟨⟨x.val - (m + 2), by have := x.isLt; omega⟩, Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, by dsimp; have := x.isLt; omega, by
                    have heq : (⟨(m + 2) + (x.val - (m + 2)), by have := x.isLt; omega⟩ : Fin ((m + 2) + 2)) = x :=
                      Fin.ext (by dsimp; omega)
                    rwa [heq]⟩⟩, fun heq => hBnl (heq ▸ Finset.mem_univ _)⟩
              rw [← hYeq, ← cutWeight_sepRight_eq G hBnl, hclaim8.2.2, ← hk3.2.1]
              exact minCutWeight_le G₁ (by omega) hBnt
            rcases hcases with hsub | hsup | hsubR | hsupR
            · exact hge1_L X hX hsub
            · rw [← cutWeight_sdiff_univ G X]
              exact hge1_R _ (isNontrivialCut_sdiff_univ hX) (by
                rw [rightShore_eq_sdiff_leftShore]; intro a ha
                exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, fun haZ => (Finset.mem_sdiff.mp ha).2 (hsup haZ)⟩)
            · exact hge1_R X hX hsubR
            · rw [← cutWeight_sdiff_univ G X]
              exact hge1_L _ (isNontrivialCut_sdiff_univ hX) (by
                intro a ha; by_contra hna
                exact (Finset.mem_sdiff.mp ha).2 (hsupR (by
                  rw [rightShore_eq_sdiff_leftShore]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, hna⟩)))
      have hstar : ∀ v : Fin ((m + 2) + 2), cutWeight G {v} = 1 := by
        intro v
        by_cases hv : v.val < m + 2
        · have heq : ({v} : Finset (Fin ((m + 2) + 2))) =
              sepEmbedLeft (m + 2) 2 {⟨v.val, by omega⟩} := by
            ext x; simp only [sepEmbedLeft, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_singleton, Fin.ext_iff]
            exact ⟨fun h => ⟨h ▸ hv, h⟩, fun ⟨_, h⟩ => h⟩
          have hnl : Fin.last (m + 2) ∉ ({⟨v.val, by omega⟩} : Finset (Fin (m + 3))) := by
            simp only [Finset.mem_singleton, Fin.ext_iff]; dsimp; omega
          rw [heq, ← cutWeight_sepLeft_eq G hnl, hclaim8.2.1]
          exact ih.2.2.1 ⟨v.val, by omega⟩
        · have heq : ({v} : Finset (Fin ((m + 2) + 2))) =
              sepEmbedRight (m + 2) 2 {⟨v.val - (m + 2), by have := v.isLt; omega⟩} := by
            ext x; simp only [sepEmbedRight, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_singleton, Fin.ext_iff]
            constructor
            · intro h; exact ⟨by omega, by omega⟩
            · rintro ⟨hge, h⟩; omega
          have hnl : Fin.last 2 ∉ ({⟨v.val - (m + 2), by have := v.isLt; omega⟩} : Finset (Fin 3)) := by
            simp only [Finset.mem_singleton, Fin.ext_iff]; have := v.isLt; dsimp; omega
          rw [heq, ← cutWeight_sepRight_eq G hnl, hclaim8.2.2]
          exact hk3.2.2.1 ⟨v.val - (m + 2), by have := v.isLt; omega⟩
      have hZ_crossless : IsCrosslessMinCut G (by omega) (leftShore (m + 2) 2) := by
        refine ⟨⟨⟨⟨⟨0, by omega⟩, by simp [leftShore]⟩, fun heq => ?_⟩, ?_⟩, ?_⟩
        · have hm : (⟨m + 2, by omega⟩ : Fin ((m + 2) + 2)) ∈ leftShore (m + 2) 2 := by
            rw [heq]; exact Finset.mem_univ _
          exact (by omega : ¬(m + 2 < m + 2)) (Finset.mem_filter.mp hm).2
        · exact hclaim8.1.trans hmc1.symm
        · intro X hX hcr
          have hgt := hcross_gt1 X hcr
          have hXw := (Finset.mem_filter.mp hX).2.2
          linarith
      have hZ_conn : IsConnectedCut G (leftShore (m + 2) 2) := by
        let t : Fin ((m + 2) + 2) := ⟨m + 2, by omega⟩
        let x₀ : Fin ((m + 2) + 2) := ⟨0, by omega⟩
        have hadj_LR : ∀ a b : Fin ((m + 2) + 2), a.val < m + 2 → m + 2 ≤ b.val →
            cutGraphAdj G (leftShore (m + 2) 2) a b := by
          intro a b ha hb
          have hne : a ≠ b := fun h => by have := congrArg Fin.val h; omega
          refine ⟨hne, hcomp (mkEdge a b hne), ?_⟩
          rw [edgeCrosses_mkEdge]; simp only [leftShore, Finset.mem_filter, Finset.mem_univ, true_and]
          have hnb : ¬(b.val < m + 2) := by omega
          simp [ha, hnb]
        have hadj_RL : ∀ a b : Fin ((m + 2) + 2), m + 2 ≤ a.val → b.val < m + 2 →
            cutGraphAdj G (leftShore (m + 2) 2) a b := by
          intro a b ha hb
          have hne : a ≠ b := fun h => by have := congrArg Fin.val h; omega
          refine ⟨hne, hcomp (mkEdge a b hne), ?_⟩
          rw [edgeCrosses_mkEdge]; simp only [leftShore, Finset.mem_filter, Finset.mem_univ, true_and]
          have hna : ¬(a.val < m + 2) := by omega
          simp [hna, hb]
        refine ⟨⟨x₀, t, hadj_LR x₀ t (by dsimp [x₀]; omega) (by dsimp [t]; omega)⟩, fun u v _ _ => ?_⟩
        by_cases hu : u.val < m + 2 <;> by_cases hv : v.val < m + 2
        · exact Relation.ReflTransGen.trans
            (Relation.ReflTransGen.single (hadj_LR u t hu (by dsimp [t]; omega)))
            (Relation.ReflTransGen.single (hadj_RL t v (by dsimp [t]; omega) hv))
        · exact Relation.ReflTransGen.single (hadj_LR u v hu (by omega))
        · exact Relation.ReflTransGen.single (hadj_RL u v (by omega) hv)
        · exact Relation.ReflTransGen.trans
            (Relation.ReflTransGen.single (hadj_RL u x₀ (by omega) (by dsimp [x₀]; omega)))
            (Relation.ReflTransGen.single (hadj_LR x₀ v (by dsimp [x₀]; omega) (by omega)))
      have hdim_eq : cutDim G (by omega) = 2 * ((m + 2) + 2) - 3 := by
        have h35 := (lemma35_sep_cutDim_bound_and_connected_eq (by omega) (by omega) G hZ_crossless).2
          hZ_conn
        rw [hclaim8.2.1, hclaim8.2.2, ih.2.2.2, hk3.2.2.2] at h35
        omega
      simpa [mergeTightGraph] using And.intro hcomp (And.intro hmc1 (And.intro hstar hdim_eq))

/-! ## Section 2: Section 6.4 Non-Connected Mincut Counterexample (`cdim = 11 < 7 + 7 - 1`) -/

/-- Exact 8-vertex, 12-edge weighted graph `G` from Section 6.4 (Figure 1): red edges
`{0,1}, {2,3}, {4,5}, {6,7}` have weight `2`, and black edges
`{0,2}, {1,3}, {1,5}, {3,7}, {0,6}, {2,4}, {4,6}, {5,7}` have weight `1`. -/
def fig1Graph : WeightedGraph 8 ℚ where
  w e :=
    let u := e.val.1.val
    let v := e.val.2.val
    if (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 4 ∧ v = 5) ∨ (u = 6 ∧ v = 7) then 2
    else if (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 1 ∧ v = 5) ∨ (u = 3 ∧ v = 7) ∨
        (u = 0 ∧ v = 6) ∨ (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 6) ∨ (u = 5 ∧ v = 7) then 1
    else 0
  w_nonneg e := by dsimp only; split_ifs <;> norm_num

/-- Exact 5-vertex, 8-edge separation graph `G₀` from Section 6.4 (Figure 2): red edges
`{0,1}, {2,3}` have weight `2`, and black edges `{0,2}, {1,3}, {0,4}, {1,4}, {2,4}, {3,4}` have
weight `1`. -/
def fig2Graph : WeightedGraph 5 ℚ where
  w e :=
    let u := e.val.1.val
    let v := e.val.2.val
    if (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 3) then 2
    else if (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨
        (u = 0 ∧ v = 4) ∨ (u = 1 ∧ v = 4) ∨ (u = 2 ∧ v = 4) ∨ (u = 3 ∧ v = 4) then 1
    else 0
  w_nonneg e := by dsimp only; split_ifs <;> norm_num

/-- Separating `fig1Graph` along `Z = leftShore 4 4 = {0,1,2,3}` yields `sepLeft fig1Graph = fig2Graph`. -/
theorem fig1_sepLeft_eq_fig2 : sepLeft (n₀ := 4) (n₁ := 4) fig1Graph = fig2Graph := by
  have hfun : ∀ e : EdgeSlot 5, (sepLeft (n₀ := 4) (n₁ := 4) fig1Graph).w e = fig2Graph.w e := by
    intro ⟨⟨a, b⟩, hab⟩
    fin_cases a <;> fin_cases b <;>
      first | exact absurd hab (by decide) |
        (dsimp only [sepLeft, fig1Graph, fig2Graph]; simp [Fin.sum_univ_four]; try decide)
  cases h1 : sepLeft (n₀ := 4) (n₁ := 4) fig1Graph with
  | mk w1 wn1 =>
      cases h2 : fig2Graph with
      | mk w2 wn2 =>
          have hw : w1 = w2 := funext fun e => by
            have := hfun e; rwa [h1, h2] at this
          subst hw; rfl

/-- Separating `fig1Graph` along `Z = leftShore 4 4` yields `sepRight fig1Graph = fig2Graph` as well. -/
theorem fig1_sepRight_eq_fig2 : sepRight (n₀ := 4) (n₁ := 4) fig1Graph = fig2Graph := by
  have hfun : ∀ e : EdgeSlot 5, (sepRight (n₀ := 4) (n₁ := 4) fig1Graph).w e = fig2Graph.w e := by
    intro ⟨⟨a, b⟩, hab⟩
    fin_cases a <;> fin_cases b <;>
      first | exact absurd hab (by decide) |
        (dsimp only [sepRight, fig1Graph, fig2Graph]; simp [Fin.sum_univ_four]; try decide)
  cases h1 : sepRight (n₀ := 4) (n₁ := 4) fig1Graph with
  | mk w1 wn1 =>
      cases h2 : fig2Graph with
      | mk w2 wn2 =>
          have hw : w1 = w2 := funext fun e => by
            have := hfun e; rwa [h1, h2] at this
          subst hw; rfl

/-- Pure `ℕ` edge-crossing indicator for bitmask `m : ℕ` on vertices `u, v : ℕ`. -/
private def maskCross (m u v : ℕ) : Bool :=
  (m / 2 ^ u) % 2 != (m / 2 ^ v) % 2

/-- Pure `ℕ` cut weight of bitmask `m` in `fig1Graph` (sums only the `12` positive-weight edges). -/
private def fig1MaskWeight (m : ℕ) : ℕ :=
  (if maskCross m 0 1 then 2 else 0) + (if maskCross m 2 3 then 2 else 0) +
  (if maskCross m 4 5 then 2 else 0) + (if maskCross m 6 7 then 2 else 0) +
  (if maskCross m 0 2 then 1 else 0) + (if maskCross m 1 3 then 1 else 0) +
  (if maskCross m 1 5 then 1 else 0) + (if maskCross m 3 7 then 1 else 0) +
  (if maskCross m 0 6 then 1 else 0) + (if maskCross m 2 4 then 1 else 0) +
  (if maskCross m 4 6 then 1 else 0) + (if maskCross m 5 7 then 1 else 0)

/-- Pure `ℤ` linear form `L` evaluated on bitmask `m` for `fig1Graph`. -/
private def fig1MaskForm (m : ℕ) : ℤ :=
  -(if maskCross m 0 2 then 1 else 0) + (if maskCross m 1 3 then 1 else 0) -
  (if maskCross m 1 5 then 1 else 0) - (if maskCross m 3 7 then 1 else 0) +
  (if maskCross m 0 6 then 1 else 0) + (if maskCross m 2 4 then 1 else 0) -
  (if maskCross m 4 6 then 1 else 0) + (if maskCross m 5 7 then 1 else 0)

/-- Pure `ℕ` cut weight of bitmask `m` in `fig2Graph` (sums only the `8` positive-weight edges). -/
private def fig2MaskWeight (m : ℕ) : ℕ :=
  (if maskCross m 0 1 then 2 else 0) + (if maskCross m 2 3 then 2 else 0) +
  (if maskCross m 0 2 then 1 else 0) + (if maskCross m 1 3 then 1 else 0) +
  (if maskCross m 0 4 then 1 else 0) + (if maskCross m 1 4 then 1 else 0) +
  (if maskCross m 2 4 then 1 else 0) + (if maskCross m 3 4 then 1 else 0)

/-- Bitmask encoding of a vertex shore `X : Finset (Fin n)`. -/
private def shoreMask {n : ℕ} (X : Finset (Fin n)) : ℕ :=
  ∑ i ∈ X, 2 ^ i.val

/-- Bit `v` of `shoreMask X` is `1` iff `v ∈ X`. -/
private theorem shoreMask_bit {n : ℕ} (X : Finset (Fin n)) (v : Fin n) :
    (shoreMask X / 2 ^ v.val) % 2 = if v ∈ X then 1 else 0 := by
  have hpow : ∀ k : ℕ, 0 < 2 ^ k := fun k => Nat.pow_pos (by omega)
  have hsplit : shoreMask X =
      (∑ i ∈ X.filter (fun j => j.val < v.val), 2 ^ i.val) +
      (if v ∈ X then 2 ^ v.val else 0) +
      2 ^ (v.val + 1) * (∑ i ∈ X.filter (fun j => v.val < j.val), 2 ^ (i.val - (v.val + 1))) := by
    unfold shoreMask
    have hdisj1 : Disjoint (X.filter fun j => j.val < v.val)
        (X.filter fun j => j.val = v.val) := by
      rw [Finset.disjoint_left]; intro a h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hdisj2 : Disjoint ((X.filter fun j => j.val < v.val) ∪ (X.filter fun j => j.val = v.val))
        (X.filter fun j => v.val < j.val) := by
      rw [Finset.disjoint_left]; intro a h1 h2
      have hgt := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with ha | ha <;> have := (Finset.mem_filter.mp ha).2 <;> omega
    have hunion : X = ((X.filter fun j => j.val < v.val) ∪ (X.filter fun j => j.val = v.val)) ∪
        (X.filter fun j => v.val < j.val) := by
      ext a; simp only [Finset.mem_union, Finset.mem_filter]; constructor
      · intro ha; rcases lt_trichotomy a.val v.val with h | h | h
        · left; left; exact ⟨ha, h⟩
        · left; right; exact ⟨ha, h⟩
        · right; exact ⟨ha, h⟩
      · rintro ((⟨ha, _⟩ | ⟨ha, _⟩) | ⟨ha, _⟩) <;> exact ha
    conv_lhs => rw [hunion]
    rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1]
    congr 1
    · congr 1
      by_cases hv : v ∈ X
      · have heq : X.filter (fun j => j.val = v.val) = {v} := by
          ext a; simp only [Finset.mem_filter, Finset.mem_singleton, Fin.ext_iff]
          exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨Fin.ext h ▸ hv, h⟩⟩
        rw [heq, Finset.sum_singleton]; simp only [hv, ↓reduceIte]
      · have heq : X.filter (fun j => j.val = v.val) = ∅ := by
          ext a; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro ha h; exact hv (Fin.ext h ▸ ha)
        rw [heq, Finset.sum_empty]; simp only [hv, ↓reduceIte]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hgt := (Finset.mem_filter.mp hi).2
      rw [← Nat.pow_add, show v.val + 1 + (i.val - (v.val + 1)) = i.val by omega]
  have hlo : (∑ i ∈ X.filter (fun j => j.val < v.val), 2 ^ i.val) < 2 ^ v.val := by
    have hsub : (X.filter fun j => j.val < v.val).image Fin.val ⊆ Finset.range v.val := by
      intro k hk; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
    have hsum_eq : (∑ i ∈ X.filter (fun j => j.val < v.val), 2 ^ i.val) =
        ∑ k ∈ (X.filter fun j => j.val < v.val).image Fin.val, 2 ^ k :=
      (Finset.sum_image (fun a _ b _ h => Fin.ext h)).symm
    have hle : ∑ k ∈ (X.filter fun j => j.val < v.val).image Fin.val, 2 ^ k ≤
        ∑ k ∈ Finset.range v.val, 2 ^ k :=
      Finset.sum_le_sum_of_subset hsub
    have hgeom : ∀ m : ℕ, (∑ k ∈ Finset.range m, 2 ^ k) + 1 = 2 ^ m := by
      intro m; induction m with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, Nat.pow_succ]; omega
    have hg := hgeom v.val
    omega
  rw [hsplit]
  set lo := ∑ i ∈ X.filter (fun j => j.val < v.val), 2 ^ i.val
  set hi := ∑ i ∈ X.filter (fun j => v.val < j.val), 2 ^ (i.val - (v.val + 1))
  have hpow_succ : 2 ^ (v.val + 1) = 2 ^ v.val * 2 := by rw [Nat.pow_succ]
  rw [hpow_succ, mul_assoc]
  by_cases hv : v ∈ X
  · simp only [hv, ↓reduceIte]
    have hq : (lo + 2 ^ v.val + 2 ^ v.val * (2 * hi)) / 2 ^ v.val = 1 + 2 * hi := by
      rw [show lo + 2 ^ v.val + 2 ^ v.val * (2 * hi) = lo + 2 ^ v.val * (1 + 2 * hi) by ring,
        Nat.add_mul_div_left _ _ (hpow v.val), Nat.div_eq_of_lt hlo, zero_add]
    rw [hq]; omega
  · simp only [hv, ↓reduceIte, add_zero]
    have hq : (lo + 2 ^ v.val * (2 * hi)) / 2 ^ v.val = 2 * hi := by
      rw [Nat.add_mul_div_left _ _ (hpow v.val), Nat.div_eq_of_lt hlo, zero_add]
    rw [hq]; omega

/-- `shoreMask X < 2 ^ n` for every `X : Finset (Fin n)`. -/
private theorem shoreMask_lt {n : ℕ} (X : Finset (Fin n)) : shoreMask X < 2 ^ n := by
  have hsub : X.image Fin.val ⊆ Finset.range n := by
    intro k hk; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hk; exact Finset.mem_range.mpr j.isLt
  have hsum_eq : shoreMask X = ∑ k ∈ X.image Fin.val, 2 ^ k :=
    (Finset.sum_image (fun a _ b _ h => Fin.ext h)).symm
  have hle : ∑ k ∈ X.image Fin.val, 2 ^ k ≤ ∑ k ∈ Finset.range n, 2 ^ k :=
    Finset.sum_le_sum_of_subset hsub
  have hgeom : ∀ m : ℕ, (∑ k ∈ Finset.range m, 2 ^ k) + 1 = 2 ^ m := by
    intro m; induction m with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, Nat.pow_succ]; omega
  have hg := hgeom n
  omega

/-- `shoreMask` is positive iff `X` is nonempty, and `< 2^n - 1` iff `X ≠ univ`. -/
private theorem shoreMask_nontrivial_bounds {n : ℕ} {X : Finset (Fin n)}
    (hnt : IsNontrivialCut n X) : 0 < shoreMask X ∧ shoreMask X < 2 ^ n - 1 := by
  have hlt := shoreMask_lt X
  constructor
  · obtain ⟨v, hv⟩ := hnt.1
    have h1 : 2 ^ v.val ≤ shoreMask X :=
      Finset.single_le_sum (f := fun i : Fin n => 2 ^ i.val) (fun _ _ => Nat.zero_le _) hv
    have hpos : 0 < 2 ^ v.val := Nat.pow_pos (by omega)
    omega
  · have hne : ∃ v : Fin n, v ∉ X := by
      by_contra hall; push Not at hall
      exact hnt.2 (Finset.eq_univ_iff_forall.mpr hall)
    obtain ⟨v, hv⟩ := hne
    have hbit := shoreMask_bit X v
    simp only [hv, ↓reduceIte] at hbit
    by_contra hge
    have heq : shoreMask X = 2 ^ n - 1 := by omega
    have hdiv : ∀ k m : ℕ, k < m → ((2 ^ m - 1) / 2 ^ k) % 2 = 1 := by
      intro k m hkm
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
      have h2 : 1 ≤ 2 ^ (m - k) := Nat.one_le_pow (m - k) 2 (by omega)
      have h3 : 2 ^ m = 2 ^ k * 2 ^ (m - k) := by rw [← Nat.pow_add, Nat.add_sub_of_le (le_of_lt hkm)]
      have h4 : 2 ^ (m - k) = 2 * 2 ^ (m - k - 1) := by
        have hmk : m - k = (m - k - 1) + 1 := by omega
        conv_lhs => rw [hmk, Nat.pow_succ, mul_comm]
      have h5 : 2 ^ m - 1 = (2 ^ k - 1) + 2 ^ k * (2 * 2 ^ (m - k - 1) - 1) := by
        have hpos : 1 ≤ 2 * 2 ^ (m - k - 1) := by omega
        calc 2 ^ m - 1 = 2 ^ k * (2 * 2 ^ (m - k - 1)) - 1 := by rw [h3, h4]
          _ = 2 ^ k * (2 * 2 ^ (m - k - 1) - 1 + 1) - 1 := by rw [Nat.sub_add_cancel hpos]
          _ = (2 ^ k - 1) + 2 ^ k * (2 * 2 ^ (m - k - 1) - 1) := by rw [Nat.mul_add, mul_one]; omega
      rw [h5, Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega)),
        Nat.div_eq_of_lt (by omega : 2 ^ k - 1 < 2 ^ k), zero_add]
      have hpos2 : 1 ≤ 2 ^ (m - k - 1) := Nat.one_le_pow _ 2 (by omega)
      omega
    have h1 := hdiv v.val n v.isLt
    rw [heq] at hbit
    omega

/-- `maskCross (shoreMask X) u v = true ↔ edgeCrosses X e`. -/
private theorem maskCross_shoreMask {n : ℕ} (X : Finset (Fin n)) (u v : Fin n) :
    (maskCross (shoreMask X) u.val v.val = true) ↔ ((u ∈ X) ≠ (v ∈ X)) := by
  unfold maskCross
  rw [shoreMask_bit X u, shoreMask_bit X v]
  by_cases hu : u ∈ X <;> by_cases hv : v ∈ X <;> simp [hu, hv]

/-- Helper converting a Prop `if` with `ℕ`-cast weight to a `Bool` `if` without case-splitting. -/
private theorem ite_bool_eq_rat_nat (p : Prop) [Decidable p] (b : Bool) (h : p ↔ b = true) (w : ℕ) :
    (if p then (w : ℚ) else 0) = ((if b then w else 0 : ℕ) : ℚ) := by
  cases b
  · have hnp : ¬p := fun hp => Bool.false_ne_true (h.mp hp)
    simp [hnp]
  · have hp : p := h.mpr rfl
    simp [hp]

/-- Helper converting a Prop `if` with `ℤ`-cast unit weight to a `Bool` `if` without case-splitting. -/
private theorem ite_bool_eq_rat_int (p : Prop) [Decidable p] (b : Bool) (h : p ↔ b = true) :
    (if p then (1 : ℚ) else 0) = ((if b then (1 : ℤ) else 0) : ℚ) := by
  cases b
  · have hnp : ¬p := fun hp => Bool.false_ne_true (h.mp hp)
    simp [hnp]
  · have hp : p := h.mpr rfl
    simp [hp]

/-- Exact list of the `12` positive-weight edges of `fig1Graph`. -/
private def fig1EdgeList : List (EdgeSlot 8) :=
  [⟨(0, 1), by decide⟩, ⟨(2, 3), by decide⟩, ⟨(4, 5), by decide⟩, ⟨(6, 7), by decide⟩,
   ⟨(0, 2), by decide⟩, ⟨(1, 3), by decide⟩, ⟨(1, 5), by decide⟩, ⟨(3, 7), by decide⟩,
   ⟨(0, 6), by decide⟩, ⟨(2, 4), by decide⟩, ⟨(4, 6), by decide⟩, ⟨(5, 7), by decide⟩]

/-- Exact list of the `8` positive-weight edges of `fig2Graph`. -/
private def fig2EdgeList : List (EdgeSlot 5) :=
  [⟨(0, 1), by decide⟩, ⟨(2, 3), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(1, 3), by decide⟩,
   ⟨(0, 4), by decide⟩, ⟨(1, 4), by decide⟩, ⟨(2, 4), by decide⟩, ⟨(3, 4), by decide⟩]

/-- Exact cut weight formula for `fig1Graph` via its `12`-edge `ℕ` bitmask weight. -/
private theorem cutWeight_fig1Graph_eq (X : Finset (Fin 8)) :
    cutWeight fig1Graph X = (fig1MaskWeight (shoreMask X) : ℚ) := by
  have hnodup : fig1EdgeList.Nodup := by decide
  have hout : ∀ e : EdgeSlot 8, e ∉ fig1EdgeList.toFinset → fig1Graph.w e = 0 := by decide
  unfold cutWeight
  rw [← Finset.sum_subset (Finset.subset_univ fig1EdgeList.toFinset)
    (fun e _ he => by rw [hout e he]; split_ifs <;> rfl)]
  rw [List.sum_toFinset _ hnodup]
  simp only [fig1EdgeList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hw : ∀ (a b : Fin 8) (hab : a < b) (w : ℕ), fig1Graph.w ⟨(a, b), hab⟩ = (w : ℚ) →
      (if edgeCrosses X ⟨(a, b), hab⟩ then fig1Graph.w ⟨(a, b), hab⟩ else 0) =
        ((if maskCross (shoreMask X) a.val b.val then w else 0 : ℕ) : ℚ) := fun a b hab w hw' => by
    rw [hw']
    exact ite_bool_eq_rat_nat _ _ (maskCross_shoreMask X a b).symm w
  rw [hw 0 1 (by decide) 2 (by decide), hw 2 3 (by decide) 2 (by decide),
      hw 4 5 (by decide) 2 (by decide), hw 6 7 (by decide) 2 (by decide),
      hw 0 2 (by decide) 1 (by decide), hw 1 3 (by decide) 1 (by decide),
      hw 1 5 (by decide) 1 (by decide), hw 3 7 (by decide) 1 (by decide),
      hw 0 6 (by decide) 1 (by decide), hw 2 4 (by decide) 1 (by decide),
      hw 4 6 (by decide) 1 (by decide), hw 5 7 (by decide) 1 (by decide)]
  unfold fig1MaskWeight
  simp only [Nat.cast_add, add_assoc]; rfl

/-- Exact cut weight formula for `fig2Graph` via its `8`-edge `ℕ` bitmask weight. -/
private theorem cutWeight_fig2Graph_eq (X : Finset (Fin 5)) :
    cutWeight fig2Graph X = (fig2MaskWeight (shoreMask X) : ℚ) := by
  have hnodup : fig2EdgeList.Nodup := by decide
  have hout : ∀ e : EdgeSlot 5, e ∉ fig2EdgeList.toFinset → fig2Graph.w e = 0 := by decide
  unfold cutWeight
  rw [← Finset.sum_subset (Finset.subset_univ fig2EdgeList.toFinset)
    (fun e _ he => by rw [hout e he]; split_ifs <;> rfl)]
  rw [List.sum_toFinset _ hnodup]
  simp only [fig2EdgeList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hw : ∀ (a b : Fin 5) (hab : a < b) (w : ℕ), fig2Graph.w ⟨(a, b), hab⟩ = (w : ℚ) →
      (if edgeCrosses X ⟨(a, b), hab⟩ then fig2Graph.w ⟨(a, b), hab⟩ else 0) =
        ((if maskCross (shoreMask X) a.val b.val then w else 0 : ℕ) : ℚ) := fun a b hab w hw' => by
    rw [hw']
    exact ite_bool_eq_rat_nat _ _ (maskCross_shoreMask X a b).symm w
  rw [hw 0 1 (by decide) 2 (by decide), hw 2 3 (by decide) 2 (by decide),
      hw 0 2 (by decide) 1 (by decide), hw 1 3 (by decide) 1 (by decide),
      hw 0 4 (by decide) 1 (by decide), hw 1 4 (by decide) 1 (by decide),
      hw 2 4 (by decide) 1 (by decide), hw 3 4 (by decide) 1 (by decide)]
  unfold fig2MaskWeight
  simp only [Nat.cast_add, add_assoc]; rfl

/-- Pure `ℕ` decidable check (factored over `Fin 16 × Fin 16` for shallow recursion):
every nontrivial `8`-vertex mask `m = 16 * hi + lo` has `fig1MaskWeight m ≥ 4`,
every weight-`4` mask does not cross `{0,1,2,3}`, and satisfies `fig1MaskForm m = 0`. -/
private theorem fig1_mask_audit :
    (∀ hi lo : Fin 16, let m := 16 * hi.val + lo.val
      0 < m → m < 255 → 4 ≤ fig1MaskWeight m) ∧
    (∀ hi lo : Fin 16, let m := 16 * hi.val + lo.val
      0 < m → m < 255 → fig1MaskWeight m = 4 →
      (m % 16 = 0 ∨ m % 16 = 15 ∨ m / 16 = 0 ∨ m / 16 = 15)) ∧
    (∀ hi lo : Fin 16, let m := 16 * hi.val + lo.val
      0 < m → m < 255 → fig1MaskWeight m = 4 → fig1MaskForm m = 0) := by
  decide

/-- Pure `ℕ` decidable check: every nontrivial `5`-vertex mask has `fig2MaskWeight ≥ 4`, and
exactly `7` `0`-avoiding nontrivial masks (`m.val % 2 = 0`) attain weight `4`. -/
private theorem fig2_mask_audit :
    (∀ m : Fin 32, 0 < m.val → m.val < 31 → 4 ≤ fig2MaskWeight m.val) ∧
    ((Finset.univ : Finset (Fin 32)).filter fun m =>
      0 < m.val ∧ m.val < 31 ∧ m.val % 2 = 0 ∧ fig2MaskWeight m.val = 4).card = 7 := by
  decide

/-- **Section 6.4 Non-Connected Mincut Counterexample (`sec64_nonconnected_cut_counterexample`):**
For `G = fig1Graph` and `Z = leftShore 4 4 = {0,1,2,3}`:
1. `minCutWeight fig1Graph = 4` and `Z` is a crossless non-star mincut of `fig1Graph`;
2. `Z` is NOT connected (`G(Z)` consists of 4 disjoint matching edges `{0,6}, {1,5}, {2,4}, {3,7}`);
3. Both separations equal `fig2Graph`, with `cutDim fig2Graph = 7`;
4. `cutDim fig1Graph = 11 < 7 + 7 - 1 = 13`, proving connectedness of `Z` in `Lemma 35` is
   strictly necessary. -/
theorem sec64_nonconnected_cut_counterexample :
    minCutWeight fig1Graph (by omega) = 4 ∧
      IsCrosslessMinCut fig1Graph (by omega) (leftShore 4 4) ∧
      ¬IsConnectedCut fig1Graph (leftShore 4 4) ∧
      sepLeft (n₀ := 4) (n₁ := 4) fig1Graph = fig2Graph ∧
      sepRight (n₀ := 4) (n₁ := 4) fig1Graph = fig2Graph ∧
      cutDim fig2Graph (by omega) = 7 ∧
      cutDim fig1Graph (by omega) = 11 ∧
      cutDim fig1Graph (by omega) <
        cutDim (sepLeft (n₀ := 4) (n₁ := 4) fig1Graph) (by omega) +
        cutDim (sepRight (n₀ := 4) (n₁ := 4) fig1Graph) (by omega) - 1 := by
  have hmc1 : minCutWeight fig1Graph (by omega) = 4 := by
    apply le_antisymm
    · calc minCutWeight fig1Graph (by omega)
          ≤ cutWeight fig1Graph (leftShore 4 4) :=
            minCutWeight_le fig1Graph (by omega) (by decide)
        _ = (fig1MaskWeight (shoreMask (leftShore 4 4)) : ℚ) := cutWeight_fig1Graph_eq _
        _ = 4 := by decide
    · obtain ⟨X, hX, hXw⟩ := exists_minCut fig1Graph (by omega)
      rw [← hXw, cutWeight_fig1Graph_eq]
      have hb := shoreMask_nontrivial_bounds hX
      have hlt := shoreMask_lt X
      have hdecomp : 16 * (shoreMask X / 16) + shoreMask X % 16 = shoreMask X := Nat.div_add_mod _ _
      have hle := fig1_mask_audit.1 ⟨shoreMask X / 16, by omega⟩ ⟨shoreMask X % 16, by omega⟩
        (by dsimp; omega) (by dsimp; omega)
      dsimp only at hle; rw [hdecomp] at hle
      exact_mod_cast hle
  have hmc2 : minCutWeight fig2Graph (by omega) = 4 := by
    apply le_antisymm
    · calc minCutWeight fig2Graph (by omega)
          ≤ cutWeight fig2Graph {0} :=
            minCutWeight_le fig2Graph (by omega) (by decide)
        _ = (fig2MaskWeight (shoreMask ({0} : Finset (Fin 5))) : ℚ) := cutWeight_fig2Graph_eq _
        _ = 4 := by decide
    · obtain ⟨X, hX, hXw⟩ := exists_minCut fig2Graph (by omega)
      rw [← hXw, cutWeight_fig2Graph_eq]
      have hb := shoreMask_nontrivial_bounds hX
      have hle := fig2_mask_audit.1 ⟨shoreMask X, shoreMask_lt X⟩ hb.1 hb.2
      exact_mod_cast hle
  have hZ_crossless : IsCrosslessMinCut fig1Graph (by omega) (leftShore 4 4) := by
    refine ⟨⟨by decide, by rw [cutWeight_fig1Graph_eq, hmc1]; decide⟩, fun X hX hcr => ?_⟩
    have hXmc := (Finset.mem_filter.mp hX).2
    have hb := shoreMask_nontrivial_bounds hXmc.1
    have hmw : fig1MaskWeight (shoreMask X) = 4 := by
      have hq : (fig1MaskWeight (shoreMask X) : ℚ) = (4 : ℚ) := by
        rw [← cutWeight_fig1Graph_eq, hXmc.2, hmc1]
      exact_mod_cast hq
    have hlt := shoreMask_lt X
    have hdecomp : 16 * (shoreMask X / 16) + shoreMask X % 16 = shoreMask X := Nat.div_add_mod _ _
    have hcases := fig1_mask_audit.2.1 ⟨shoreMask X / 16, by omega⟩ ⟨shoreMask X % 16, by omega⟩
      (by dsimp; omega) (by dsimp; omega) (by dsimp; rw [hdecomp]; exact hmw)
    dsimp only at hcases; rw [hdecomp] at hcases
    -- Translate `m % 16 ∈ {0, 15}` / `m / 16 ∈ {0, 15}` to non-crossing with `leftShore 4 4`.
    have hbit : ∀ v : Fin 8, (shoreMask X / 2 ^ v.val) % 2 = if v ∈ X then 1 else 0 :=
      shoreMask_bit X
    have hmod_bit : ∀ v : Fin 8, v.val < 4 →
        (shoreMask X % 16 / 2 ^ v.val) % 2 = if v ∈ X then 1 else 0 := by
      intro v hv
      rw [← hbit v]
      have hv4 : v.val < 4 := hv
      interval_cases hvv : v.val <;> omega
    have hdiv_bit : ∀ v : Fin 8, 4 ≤ v.val →
        ((shoreMask X / 16) / 2 ^ (v.val - 4)) % 2 = if v ∈ X then 1 else 0 := by
      intro v hv
      rw [← hbit v, Nat.div_div_eq_div_mul, ← show 2 ^ 4 = 16 from by norm_num, ← Nat.pow_add,
        show 4 + (v.val - 4) = v.val by omega]
    rcases hcases with h0 | h15 | h0 | h15
    · obtain ⟨v, hv⟩ := hcr.1.1
      have hvX := (Finset.mem_inter.mp hv).1
      have hvL := (Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).2
      have := hmod_bit v hvL; rw [h0] at this; simp [hvX] at this
    · obtain ⟨v, hv⟩ := hcr.1.2.2
      have hvL := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).2
      have hvX := (Finset.mem_sdiff.mp hv).2
      have := hmod_bit v hvL; rw [h15] at this
      have h1 : (15 / 2 ^ v.val) % 2 = 1 := by
        have : v.val < 4 := hvL; interval_cases v.val <;> decide
      simp [hvX, h1] at this
    · obtain ⟨v, hv⟩ := hcr.1.2.1
      have hvX := (Finset.mem_sdiff.mp hv).1
      have hvR : 4 ≤ v.val := by
        have := (Finset.mem_sdiff.mp hv).2; simp [leftShore] at this; exact this
      have := hdiv_bit v hvR; rw [h0] at this; simp [hvX] at this
    · obtain ⟨v, hv⟩ := hcr.2
      have hvX := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv).1).2
      have hvR : 4 ≤ v.val := by
        have := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv).2).2; simp [leftShore] at this; exact this
      have := hdiv_bit v hvR; rw [h15] at this
      have h1 : (15 / 2 ^ (v.val - 4)) % 2 = 1 := by
        have : v.val - 4 < 4 := by have := v.isLt; omega
        interval_cases (v.val - 4) <;> decide
      simp [hvX, h1] at this
  have hZ_not_conn : ¬IsConnectedCut fig1Graph (leftShore 4 4) := by
    intro hconn
    have hinc0 : cutIncident fig1Graph (leftShore 4 4) ⟨0, by omega⟩ :=
      ⟨⟨6, by omega⟩, by decide, by decide, by decide⟩
    have hinc1 : cutIncident fig1Graph (leftShore 4 4) ⟨1, by omega⟩ :=
      ⟨⟨5, by omega⟩, by decide, by decide, by decide⟩
    have hreach := hconn.2 ⟨0, by omega⟩ ⟨1, by omega⟩ hinc0 hinc1
    -- Component of vertex `0` in `G(Z)` is strictly `{0, 6}` (does not contain `1`).
    have hdec : ∀ x y : Fin 8, (x = 0 ∨ x = 6) →
        cutGraphAdj fig1Graph (leftShore 4 4) x y → y = 0 ∨ y = 6 := by
      intro x y hx ⟨hne, hw, hcr⟩
      rcases hx with rfl | rfl <;> fin_cases y
      · exact Or.inl rfl
      · exfalso; rw [edgeCrosses_mkEdge] at hcr; simp [leftShore] at hcr
      · exfalso; rw [edgeCrosses_mkEdge] at hcr; simp [leftShore] at hcr
      · exfalso; rw [edgeCrosses_mkEdge] at hcr; simp [leftShore] at hcr
      · exfalso; dsimp [fig1Graph, mkEdge] at hw; norm_num at hw
      · exfalso; dsimp [fig1Graph, mkEdge] at hw; norm_num at hw
      · exact Or.inr rfl
      · exfalso; dsimp [fig1Graph, mkEdge] at hw; norm_num at hw
      · exact Or.inl rfl
      · exfalso; dsimp [fig1Graph, mkEdge] at hw; norm_num at hw
      · exfalso; dsimp [fig1Graph, mkEdge] at hw; norm_num at hw
      · exfalso; dsimp [fig1Graph, mkEdge] at hw; norm_num at hw
      · exfalso; rw [edgeCrosses_mkEdge] at hcr; simp [leftShore] at hcr
      · exfalso; rw [edgeCrosses_mkEdge] at hcr; simp [leftShore] at hcr
      · exact Or.inr rfl
      · exfalso; rw [edgeCrosses_mkEdge] at hcr; simp [leftShore] at hcr
    have hinv : ∀ u : Fin 8, Relation.ReflTransGen (cutGraphAdj fig1Graph (leftShore 4 4))
        0 u → u = 0 ∨ u = 6 := by
      intro u hr
      induction hr with
      | refl => exact Or.inl rfl
      | tail _ hstep ih => exact hdec _ _ ih hstep
    rcases hinv 1 hreach with h | h <;> simp [Fin.ext_iff] at h
  -- Compute `cutDim fig2Graph = 7`.
  have hdim2 : cutDim fig2Graph (by omega) = 7 := by
    have hbeach2 : (beach (by omega : 0 < 5) (minCuts fig2Graph (by omega))).card ≤ 7 := by
      let f : Finset (Fin 5) → Fin 32 := fun X => ⟨shoreMask X, shoreMask_lt X⟩
      have hf_inj : Function.Injective f := by
        intro X Y h
        have hm : shoreMask X = shoreMask Y := congrArg Fin.val h
        ext v
        have h1 := shoreMask_bit X v; have h2 := shoreMask_bit Y v
        rw [hm] at h1; rw [h1] at h2
        by_cases hx : v ∈ X <;> by_cases hy : v ∈ Y <;> simp [hx, hy] at h2 ⊢
      have hsub : (beach (by omega : 0 < 5) (minCuts fig2Graph (by omega))).image f ⊆
          (Finset.univ : Finset (Fin 32)).filter fun m =>
            0 < m.val ∧ m.val < 31 ∧ m.val % 2 = 0 ∧ fig2MaskWeight m.val = 4 := by
        intro m hm
        obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hm
        obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hY
        have hXmc := (Finset.mem_filter.mp hX).2
        have hYnt := isNontrivialCut_beachShore (by omega : 0 < 5) hXmc.1
        have hY0 := zero_not_mem_beachShore (by omega : 0 < 5) X
        have hb := shoreMask_nontrivial_bounds hYnt
        have hmw : fig2MaskWeight (shoreMask (beachShore (by omega) X)) = 4 := by
          have hq : (fig2MaskWeight (shoreMask (beachShore (by omega) X)) : ℚ) = (4 : ℚ) := by
            rw [← cutWeight_fig2Graph_eq, cutWeight_beachShore, hXmc.2, hmc2]
          exact_mod_cast hq
        have hmod2 : shoreMask (beachShore (by omega) X) % 2 = 0 := by
          have hbit0 := shoreMask_bit (beachShore (by omega) X) ⟨0, by omega⟩
          simp only [hY0, ↓reduceIte, Nat.pow_zero, Nat.div_one] at hbit0
          exact hbit0
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb.1, hb.2, hmod2, hmw⟩
      calc (beach (by omega : 0 < 5) (minCuts fig2Graph (by omega))).card
          = ((beach (by omega : 0 < 5) (minCuts fig2Graph (by omega))).image f).card :=
            (Finset.card_image_of_injective _ hf_inj).symm
        _ ≤ _ := Finset.card_le_card hsub
        _ = 7 := fig2_mask_audit.2
    have hle2 : cutDim fig2Graph (by omega) ≤ 7 := by
      have hspan_eq : minCutSpan fig2Graph (by omega) =
          Submodule.span ℚ
            ((beach (by omega : 0 < 5) (minCuts fig2Graph (by omega))).image (cutEdgeVec fig2Graph) :
              Set (EdgeSlot 5 → ℚ)) := by
        apply le_antisymm
        · rw [minCutSpan, Submodule.span_le]
          intro v hv; obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hv
          rw [← cutEdgeVec_beachShore fig2Graph (by omega : 0 < 5) X]
          exact Submodule.subset_span (Finset.mem_image.mpr
            ⟨beachShore (by omega) X, Finset.mem_image.mpr ⟨X, hX, rfl⟩, rfl⟩)
        · rw [Submodule.span_le]
          intro v hv; obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hv
          obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hY
          rw [cutEdgeVec_beachShore]
          exact Submodule.subset_span (Finset.mem_image.mpr ⟨X, hX, rfl⟩)
      unfold cutDim
      rw [hspan_eq]
      calc Module.finrank ℚ _
          ≤ ((beach (by omega : 0 < 5) (minCuts fig2Graph (by omega))).image
              (cutEdgeVec fig2Graph)).card := by
            simpa using finrank_span_le_card (R := ℚ)
              ((beach (by omega : 0 < 5) (minCuts fig2Graph (by omega))).image
                (cutEdgeVec fig2Graph) : Set (EdgeSlot 5 → ℚ))
        _ ≤ (beach (by omega : 0 < 5) (minCuts fig2Graph (by omega))).card := Finset.card_image_le
        _ ≤ 7 := hbeach2
    -- 7 explicit mincuts of `fig2Graph`: `{0}, {1}, {2}, {3}, {4}, {0,1}, {2,3}`.
    let sh2 : Fin 7 → Finset (Fin 5) :=
      ![{0}, {1}, {2}, {3}, {4}, {0, 1}, {2, 3}]
    have hsh2_mc : ∀ i : Fin 7, sh2 i ∈ minCuts fig2Graph (by omega) := by
      intro i
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · fin_cases i <;> decide
      · rw [cutWeight_fig2Graph_eq, hmc2]; fin_cases i <;> decide
    have hli2 : LinearIndependent ℚ (fun i : Fin 7 => cutEdgeVec fig2Graph (sh2 i)) := by
      rw [Fintype.linearIndependent_iff]
      intro α hsum
      have he01 := congrFun hsum ⟨(0, 1), by decide⟩
      have he23 := congrFun hsum ⟨(2, 3), by decide⟩
      have he02 := congrFun hsum ⟨(0, 2), by decide⟩
      have he13 := congrFun hsum ⟨(1, 3), by decide⟩
      have he04 := congrFun hsum ⟨(0, 4), by decide⟩
      have he14 := congrFun hsum ⟨(1, 4), by decide⟩
      have he24 := congrFun hsum ⟨(2, 4), by decide⟩
      have he34 := congrFun hsum ⟨(3, 4), by decide⟩
      simp only [Finset.sum_apply, Fin.sum_univ_succ, Finset.univ_unique, Finset.sum_singleton,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sh2, Matrix.cons_val_zero,
        Matrix.cons_val_succ] at he01 he23 he02 he13 he04 he14 he24 he34
      norm_num [cutEdgeVec, fig2Graph, edgeCrosses] at he01 he23 he02 he13 he04 he14 he24 he34
      have h0 : α 0 = 0 := by linarith
      have h1 : α 1 = 0 := by linarith
      have h2 : α 2 = 0 := by linarith
      have h3 : α 3 = 0 := by linarith
      have h4 : α 4 = 0 := by linarith
      have h5 : α 5 = 0 := by linarith
      have h6 : α 6 = 0 := by linarith
      intro i; fin_cases i
      · exact h0
      · exact h1
      · exact h2
      · exact h3
      · exact h4
      · exact h5
      · exact h6
    have hge2 : 7 ≤ cutDim fig2Graph (by omega) := by
      have hsub : Submodule.span ℚ (Set.range fun i : Fin 7 => cutEdgeVec fig2Graph (sh2 i)) ≤
          minCutSpan fig2Graph (by omega) := by
        rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
        exact Submodule.subset_span (Finset.mem_image.mpr ⟨sh2 i, hsh2_mc i, rfl⟩)
      have hfr := finrank_span_eq_card hli2
      rw [Fintype.card_fin] at hfr
      exact hfr ▸ Submodule.finrank_mono hsub
    omega
  -- Compute `cutDim fig1Graph = 11`.
  have hdim1 : cutDim fig1Graph (by omega) = 11 := by
    -- Upper bound `≤ 11`: every mincut lies in `supportSpan` (`dim ≤ 12`) AND in `ker L` where `L`
    -- is non-zero on `supportSpan` (`L(Pi.single (5,7) 1) = 1`).
    let supSpan : Submodule ℚ (EdgeSlot 8 → ℚ) :=
      Submodule.span ℚ ((supportEdges fig1Graph).image
        (fun e => Pi.single (M := fun _ : EdgeSlot 8 => ℚ) e (1 : ℚ)) :
        Set (EdgeSlot 8 → ℚ))
    have hsup_card : (supportEdges fig1Graph).card = 12 := by decide
    have hsup_dim_le : Module.finrank ℚ supSpan ≤ 12 := by
      calc Module.finrank ℚ supSpan
          ≤ ((supportEdges fig1Graph).image
              (fun e => Pi.single (M := fun _ : EdgeSlot 8 => ℚ) e (1 : ℚ))).card := by
            simpa using finrank_span_le_card (R := ℚ)
              ((supportEdges fig1Graph).image
                (fun e => Pi.single (M := fun _ : EdgeSlot 8 => ℚ) e (1 : ℚ)) :
                Set (EdgeSlot 8 → ℚ))
        _ ≤ (supportEdges fig1Graph).card := Finset.card_image_le
        _ = 12 := hsup_card
    have hmc_le_sup : minCutSpan fig1Graph (by omega) ≤ supSpan := by
      rw [minCutSpan, Submodule.span_le]
      intro v hv; obtain ⟨X, _, rfl⟩ := Finset.mem_image.mp hv
      have hdecomp : cutEdgeVec fig1Graph X =
          ∑ e ∈ supportEdges fig1Graph,
            (cutEdgeVec fig1Graph X e) • Pi.single (M := fun _ : EdgeSlot 8 => ℚ) e (1 : ℚ) := by
        funext e₀
        rw [Finset.sum_apply]
        by_cases he₀ : e₀ ∈ supportEdges fig1Graph
        · rw [Finset.sum_eq_single e₀]
          · simp
          · intro e _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
          · intro h; exact False.elim (h he₀)
        · rw [Finset.sum_eq_zero]
          · simp [cutEdgeVec, (mem_supportEdges fig1Graph e₀).not.mp he₀]
          · intro e he; simp [Pi.single_eq_of_ne (fun h : e₀ = e => he₀ (h ▸ he))]
      rw [hdecomp]
      exact Submodule.sum_mem _ fun e he =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image.mpr ⟨e, he, rfl⟩))
    let L : (EdgeSlot 8 → ℚ) →ₗ[ℚ] ℚ :=
      { toFun := fun v =>
          -v ⟨(0, 2), by decide⟩ + v ⟨(1, 3), by decide⟩ - v ⟨(1, 5), by decide⟩ -
          v ⟨(3, 7), by decide⟩ + v ⟨(0, 6), by decide⟩ + v ⟨(2, 4), by decide⟩ -
          v ⟨(4, 6), by decide⟩ + v ⟨(5, 7), by decide⟩
        map_add' := fun u v => by simp only [Pi.add_apply]; ring
        map_smul' := fun c v => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    have hL_zero_mc : ∀ X ∈ minCuts fig1Graph (by omega), L (cutEdgeVec fig1Graph X) = 0 := by
      intro X hX
      have hXmc := (Finset.mem_filter.mp hX).2
      have hb := shoreMask_nontrivial_bounds hXmc.1
      have hmw : fig1MaskWeight (shoreMask X) = 4 := by
        have hq : (fig1MaskWeight (shoreMask X) : ℚ) = (4 : ℚ) := by
          rw [← cutWeight_fig1Graph_eq, hXmc.2, hmc1]
        exact_mod_cast hq
      have hlt := shoreMask_lt X
      have hdecomp : 16 * (shoreMask X / 16) + shoreMask X % 16 = shoreMask X := Nat.div_add_mod _ _
      have hform := fig1_mask_audit.2.2 ⟨shoreMask X / 16, by omega⟩ ⟨shoreMask X % 16, by omega⟩
        (by dsimp; omega) (by dsimp; omega) (by dsimp; rw [hdecomp]; exact hmw)
      dsimp only at hform; rw [hdecomp] at hform
      have hL_eq : L (cutEdgeVec fig1Graph X) = (fig1MaskForm (shoreMask X) : ℚ) := by
        dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
        have hcv : ∀ (a b : Fin 8) (hab : a < b), 0 < fig1Graph.w ⟨(a, b), hab⟩ →
            cutEdgeVec fig1Graph X ⟨(a, b), hab⟩ =
              ((if maskCross (shoreMask X) a.val b.val then (1 : ℤ) else 0) : ℚ) := fun a b hab hw => by
          unfold cutEdgeVec; simp only [hw, true_and]
          exact ite_bool_eq_rat_int _ _ (maskCross_shoreMask X a b).symm
        rw [hcv 0 2 (by decide) (by decide), hcv 1 3 (by decide) (by decide),
            hcv 1 5 (by decide) (by decide), hcv 3 7 (by decide) (by decide),
            hcv 0 6 (by decide) (by decide), hcv 2 4 (by decide) (by decide),
            hcv 4 6 (by decide) (by decide), hcv 5 7 (by decide) (by decide)]
        unfold fig1MaskForm
        simp only [Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_ite, Int.cast_one, Int.cast_zero]
        rfl
      rw [hL_eq, hform]; norm_num
    have hL_ker : minCutSpan fig1Graph (by omega) ≤ LinearMap.ker L := by
      rw [minCutSpan, Submodule.span_le]
      intro v hv; obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hv
      exact hL_zero_mc X hX
    have hmc_lt_sup : minCutSpan fig1Graph (by omega) < supSpan := by
      refine lt_of_le_of_ne hmc_le_sup fun heq => ?_
      have he57 : (⟨(5, 7), by decide⟩ : EdgeSlot 8) ∈ supportEdges fig1Graph := by decide
      have hmem : Pi.single (M := fun _ : EdgeSlot 8 => ℚ)
          (⟨(5, 7), by decide⟩ : EdgeSlot 8) (1 : ℚ) ∈
          minCutSpan fig1Graph (by omega) := by
        rw [heq]; exact Submodule.subset_span (Finset.mem_image.mpr ⟨_, he57, rfl⟩)
      have h0 : L (Pi.single (M := fun _ : EdgeSlot 8 => ℚ)
          (⟨(5, 7), by decide⟩ : EdgeSlot 8) (1 : ℚ)) = 0 := hL_ker hmem
      have h1 : L (Pi.single (M := fun _ : EdgeSlot 8 => ℚ)
          (⟨(5, 7), by decide⟩ : EdgeSlot 8) (1 : ℚ)) = 1 := by
        dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
        simp
      linarith
    have hle1 : cutDim fig1Graph (by omega) ≤ 11 := by
      have hlt : cutDim fig1Graph (by omega) < Module.finrank ℚ supSpan :=
        Submodule.finrank_lt_finrank_of_lt hmc_lt_sup
      omega
    -- Lower bound `≥ 11`: 11 explicit linearly independent mincuts of `fig1Graph` (all 13 except `{0}`, `{4}`).
    let sh1 : Fin 11 → Finset (Fin 8) :=
      ![{1}, {2}, {3}, {5}, {6}, {7}, {0, 1}, {2, 3}, {4, 5}, {6, 7}, {0, 1, 2, 3}]
    have hsh1_mc : ∀ i : Fin 11, sh1 i ∈ minCuts fig1Graph (by omega) := by
      intro i
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · fin_cases i <;> decide
      · rw [cutWeight_fig1Graph_eq, hmc1]; fin_cases i <;> decide
    have hli1 : LinearIndependent ℚ (fun i : Fin 11 => cutEdgeVec fig1Graph (sh1 i)) := by
      rw [Fintype.linearIndependent_iff]
      intro α hsum
      have he01 := congrFun hsum ⟨(0, 1), by decide⟩
      have he23 := congrFun hsum ⟨(2, 3), by decide⟩
      have he45 := congrFun hsum ⟨(4, 5), by decide⟩
      have he67 := congrFun hsum ⟨(6, 7), by decide⟩
      have he02 := congrFun hsum ⟨(0, 2), by decide⟩
      have he13 := congrFun hsum ⟨(1, 3), by decide⟩
      have he15 := congrFun hsum ⟨(1, 5), by decide⟩
      have he37 := congrFun hsum ⟨(3, 7), by decide⟩
      have he06 := congrFun hsum ⟨(0, 6), by decide⟩
      have he24 := congrFun hsum ⟨(2, 4), by decide⟩
      have he46 := congrFun hsum ⟨(4, 6), by decide⟩
      have he57 := congrFun hsum ⟨(5, 7), by decide⟩
      simp only [Finset.sum_apply, Fin.sum_univ_succ, Finset.univ_unique, Finset.sum_singleton,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sh1, Matrix.cons_val_zero,
        Matrix.cons_val_succ] at he01 he23 he45 he67 he02 he13 he15 he37 he06 he24 he46 he57
      norm_num [cutEdgeVec, fig1Graph, edgeCrosses] at he01 he23 he45 he67 he02 he13 he15 he37 he06 he24 he46 he57
      have h0 : α 0 = 0 := by linarith
      have h1 : α 1 = 0 := by linarith
      have h2 : α 2 = 0 := by linarith
      have h3 : α 3 = 0 := by linarith
      have h4 : α 4 = 0 := by linarith
      have h5 : α 5 = 0 := by linarith
      have h6 : α 6 = 0 := by linarith
      have h7 : α 7 = 0 := by linarith
      have h8 : α 8 = 0 := by linarith
      have h9 : α 9 = 0 := by linarith
      have h10 : α 10 = 0 := by linarith
      intro i; fin_cases i
      · exact h0
      · exact h1
      · exact h2
      · exact h3
      · exact h4
      · exact h5
      · exact h6
      · exact h7
      · exact h8
      · exact h9
      · exact h10
    have hge1 : 11 ≤ cutDim fig1Graph (by omega) := by
      have hsub : Submodule.span ℚ (Set.range fun i : Fin 11 => cutEdgeVec fig1Graph (sh1 i)) ≤
          minCutSpan fig1Graph (by omega) := by
        rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
        exact Submodule.subset_span (Finset.mem_image.mpr ⟨sh1 i, hsh1_mc i, rfl⟩)
      have hfr := finrank_span_eq_card hli1
      rw [Fintype.card_fin] at hfr
      exact hfr ▸ Submodule.finrank_mono hsub
    omega
  refine ⟨hmc1, hZ_crossless, hZ_not_conn, fig1_sepLeft_eq_fig2, fig1_sepRight_eq_fig2,
    hdim2, hdim1, ?_⟩
  rw [fig1_sepLeft_eq_fig2, fig1_sepRight_eq_fig2, hdim1, hdim2]
  omega

end PNP.LLSZ21SepMergeAndCounterexampleCore
