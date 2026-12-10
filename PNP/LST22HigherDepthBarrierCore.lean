/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.LST22LopsidedOptimalBarrierTheorem
import PNP.HeytingFPBinaryBridge
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Depth-3 Lower Bound (`Prop 25`/`Thm 4`), Higher-Depth Barrier (`Thm 27`/`Lem 28`), & `Type 0` Witnesses

Companion module to `PNP.LST22LopsidedOptimalBarrierTheorem` completing Sections 4 and 5 of
Nutan Limaye, Srikanth Srinivasan, and Sébastien Tavenas (*On the Partial Derivative Method Applied
to Lopsided Set-Multilinear Polynomials*, *CCC 2022*, LIPIcs Vol. 234, Art. 32,
`https://doi.org/10.4230/LIPIcs.CCC.2022.32`; full ECCC Report TR22-090,
`https://eccc.weizmann.ac.il/report/2022/090/`), plus exact repairs and clocked `BinaryMachine`
(`Type 0`) realizations:

1. **Optimal Quartic Depth-3 Lower Bound (`Section 1`, `Proposition 25` & `Theorem 4`):**
   - Formalizes `prop25Word` (`Fin (k^4) → ℚ`, correcting the PDF `d'^{13/4}` exponent misprint to
     `d'^{3/4}`), proves `lst22_prop25_depth3_nodebias_lb` (`Nodebias_3 ≥ d'^{1/4} / 4`), integer
     scaling witness `prop25IntWord` / `lst22_prop25_intWord_spec`, and `lst22_theorem4_optimal_depth3`
     (`max_W Treebias_3(W) = Θ(d^{1/4})` and `N^{Ω(d^{1/4})}` lower bounds for `IMM` via
     `PNP.LST22DyadicTightnessAndIMMLem7Core`, strictly improving `PNP.LSTConstantDepthConversionCore`).
2. **Higher-Depth Saturation Barrier (`Section 2`, `Theorem 27` / `Theorem 5`, `Lemma 28`):**
   - Explicit falsification (`lst22_orig_C_delta_fails_13_14`) proving the paper's original
     `C_Δ = 2 · 2^{Δ · Γ(Δ)}` fails both `(13)` and `(14)` log thresholds at `Δ = 1025`.
   - Repaired `lst22RepairedC Δ = 2 · 2^{Δ · ⌈log₂ Δ⌉ · Γ(Δ)}` passing `(12)–(14)` unconditionally
     for all `Δ ≥ 1025` without calculus, using `Real.log_le_sub_one_of_pos`, `Real.add_one_le_exp`,
     and `(8 / 35) / ln 2 < 1 / 3` (`24 / 35 < ln 2`), proving `lst22_lemma28_higher_depth_halving`
     and `lst22_theorem27_higher_depth_barrier` (`Nodebias_Δ(W) ≤ C_Δ · d^{1 / Γ(Δ)}`).
3. **Physical Clocked `BinaryMachine` Witnesses (`Section 3`):**
   - `Type 0` polynomial-time `BMPolyTimeFn` and `BMDecidableInP` realizations via
     `PNP.HeytingFPBinaryBridge`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.LST22HigherDepthBarrierCore

open PNP.LSTSetMultilinearImbalancedCore
open PNP.LSTConstantDepthConversionCore
open PNP.LST22TreebiasDirichletCore
open PNP.LST22UPTAndIMMLopsidedCore
open PNP.LST22DyadicTightnessAndIMMLem7Core
open PNP.LST22LopsidedOptimalBarrierTheorem

/-! ## Section 1: Depth-3 Lower Bound (`Proposition 25`, `[E-TR22-5]`) & `Theorem 4` -/

private def qFloor (r : ℚ) : Nat :=
  r.num.toNat / r.den

private theorem qFloor_le {r : ℚ} (hr : 0 ≤ r) : ((qFloor r : Nat) : ℚ) ≤ r := by
  have hden_pos : (0 : ℚ) < (r.den : ℚ) := by exact_mod_cast r.den_pos
  have hnum_nn : (0 : ℤ) ≤ r.num := Rat.num_nonneg.mpr hr
  have hdiv : ((qFloor r * r.den : Nat) : ℚ) ≤ (r.num.toNat : ℚ) := by
    exact_mod_cast Nat.div_mul_le_self r.num.toNat r.den
  have hnum_q : (r.num.toNat : ℚ) = (r.num : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hnum_nn
  rw [Nat.cast_mul] at hdiv
  nth_rw 2 [← Rat.num_div_den r]
  rw [le_div_iff₀ hden_pos, ← hnum_q]
  exact hdiv

private theorem lt_qFloor_add_one {r : ℚ} (hr : 0 ≤ r) : r < ((qFloor r : Nat) : ℚ) + 1 := by
  have hden_pos : (0 : ℚ) < (r.den : ℚ) := by exact_mod_cast r.den_pos
  have hnum_nn : (0 : ℤ) ≤ r.num := Rat.num_nonneg.mpr hr
  have hdiv_lt : r.num.toNat < (qFloor r + 1) * r.den := by
    have hdm := Nat.div_add_mod r.num.toNat r.den
    have hmod := Nat.mod_lt r.num.toNat r.den_pos
    dsimp only [qFloor]; nlinarith
  have hdiv_q : (r.num.toNat : ℚ) < ((qFloor r : ℚ) + 1) * (r.den : ℚ) := by
    have : (r.num.toNat : ℚ) < (((qFloor r + 1) * r.den : Nat) : ℚ) := by exact_mod_cast hdiv_lt
    push_cast at this; exact this
  have hnum_q : (r.num.toNat : ℚ) = (r.num : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hnum_nn
  nth_rw 1 [← Rat.num_div_den r]
  rw [div_lt_iff₀ hden_pos, ← hnum_q]
  exact hdiv_q

private theorem abs_int_sub_small_frac {M : ℤ} {δ : ℚ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    δ ≤ |(M : ℚ) - δ| := by
  by_cases hM0 : M = 0
  · subst hM0; simp [abs_of_pos hδ0]
  · by_cases hMp : 1 ≤ M
    · have hM_q : (1 : ℚ) ≤ (M : ℚ) := by exact_mod_cast hMp
      have hpos : 0 ≤ (M : ℚ) - δ := by linarith
      rw [abs_of_nonneg hpos]; linarith
    · have hMn : M ≤ -1 := by omega
      have hM_q : (M : ℚ) ≤ -1 := by exact_mod_cast hMn
      have hneg : (M : ℚ) - δ ≤ 0 := by linarith
      rw [abs_of_nonpos hneg]; linarith

private theorem abs_int_add_small_frac {M : ℤ} {δ : ℚ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    δ ≤ |(M : ℚ) + δ| := by
  have h := abs_int_sub_small_frac (M := -M) hδ0 hδ1
  have heq : ((-M : ℤ) : ℚ) - δ = -((M : ℚ) + δ) := by push_cast; ring
  rw [heq, abs_neg] at h
  exact h

/-- Explicit hard weight vector `prop25Word k hk : Fin (k^4) → ℚ` for `Proposition 25` (`k ≥ 2`). -/
noncomputable def prop25Word (k : Nat) (_hk : 2 ≤ k) : Fin (k ^ 4) → ℚ :=
  let s_step : ℚ := 2 - 1 / (k : ℚ) + 1 / (2 * (k : ℚ) ^ 3)
  let q : Nat := qFloor (((k ^ 4 : Nat) : ℚ) / s_step + 1 / 2)
  fun i => if i.val < q then 1 - 1 / (k : ℚ) + 1 / (2 * (k : ℚ) ^ 3) else -1

private theorem prop25Word_pos {k : Nat} (hk : 2 ≤ k) {i : Fin (k ^ 4)}
    (hi : i.val < qFloor (((k ^ 4 : Nat) : ℚ) / (2 - 1 / (k : ℚ) + 1 / (2 * (k : ℚ) ^ 3)) + 1 / 2)) :
    prop25Word k hk i = 1 - 1 / (k : ℚ) + 1 / (2 * (k : ℚ) ^ 3) := by
  simp only [prop25Word, hi, ↓reduceIte]

private theorem prop25Word_neg {k : Nat} (hk : 2 ≤ k) {i : Fin (k ^ 4)}
    (hi : ¬ i.val < qFloor (((k ^ 4 : Nat) : ℚ) / (2 - 1 / (k : ℚ) + 1 / (2 * (k : ℚ) ^ 3)) + 1 / 2)) :
    prop25Word k hk i = -1 := by
  simp only [prop25Word, hi, ↓reduceIte]

private def prop25PList {k : Nat} (q : Nat) (xs : List (Fin (k ^ 4))) : Nat :=
  (xs.filter (fun i => decide (i.val < q))).length

private def prop25MList {k : Nat} (q : Nat) (xs : List (Fin (k ^ 4))) : Nat :=
  (xs.filter (fun i => decide (q ≤ i.val))).length

private theorem prop25_len_split {k : Nat} (q : Nat) (xs : List (Fin (k ^ 4))) :
    xs.length = prop25PList q xs + prop25MList q xs := by
  induction xs with
  | nil => simp [prop25PList, prop25MList]
  | cons x xs ih =>
      dsimp only [prop25PList, prop25MList] at ih ⊢
      by_cases hxq : x.val < q
      · have hxq2 : ¬ q ≤ x.val := by omega
        simp [hxq, hxq2, ih]; omega
      · have hxq2 : q ≤ x.val := by omega
        simp [hxq, hxq2, ih]; omega

private theorem prop25_pList_flatten {k : Nat} (q : Nat) (cs : List (WTree (Fin (k ^ 4)))) :
    prop25PList q (cs.map WTree.leafList).flatten = (cs.map (fun c => prop25PList q c.leafList)).sum := by
  induction cs with
  | nil => simp [prop25PList]
  | cons c cs ih =>
      simp only [List.map_cons, List.flatten_cons, List.sum_cons, ← ih]
      dsimp only [prop25PList]; rw [List.filter_append, List.length_append]

private theorem prop25_depth1_bound {k : Nat} (hk3 : 3 ≤ k) (q : Nat) (α : Fin (k ^ 4) → ℚ)
    (hα_ge_half : ∀ i : Fin (k ^ 4), (1 / 2 : ℚ) < |α i|)
    (hsumVal_formula : ∀ U : WTree (Fin (k ^ 4)),
      U.sumVal α = ((prop25PList q U.leafList : ℤ) - (prop25MList q U.leafList : ℤ) : ℚ) -
        (prop25PList q U.leafList : ℚ) * (1 / (k : ℚ) - 1 / (2 * (k : ℚ) ^ 3)))
    (U : WTree (Fin (k ^ 4))) (_hUNE : U.NonEmptyChildren) (hU1 : U.depth ≤ 1)
    (hUnb : U.nodeBias α < (k : ℚ) / 4) :
    (prop25PList q U.leafList : ℚ) ≤ 2 * (k : ℚ) * |U.sumVal α| := by
  have hk3_q : (3 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk3
  have hk_pos : (0 : ℚ) < (k : ℚ) := by linarith
  have hk3_pos : (0 : ℚ) < 2 * (k : ℚ) ^ 3 := by positivity
  cases hU : U with
  | leaf i =>
      have hp1 : prop25PList q (WTree.leaf i).leafList ≤ 1 := by
        rw [WTree.leafList_leaf]; dsimp only [prop25PList]
        exact (List.length_filter_le _ [i]).trans (by simp)
      have h1 : ((prop25PList q (WTree.leaf i).leafList : Nat) : ℚ) ≤ 1 := by exact_mod_cast hp1
      have h2k' : 2 * (k : ℚ) * (1 / 2 : ℚ) ≤ 2 * (k : ℚ) * |(WTree.leaf i).sumVal α| :=
        mul_le_mul_of_nonneg_left
          (by simp only [WTree.sumVal_leaf]; exact (hα_ge_half i).le) (by positivity)
      linarith
  | node cs =>
      rw [hU] at hU1 hUnb
      have hcs_leaf : ∀ c ∈ cs, ∃ i : Fin (k ^ 4), c = .leaf i := fun c hc => by
        cases hc_eq : c with
        | leaf i => exact ⟨i, rfl⟩
        | node _ =>
            exfalso
            have hm : c.depth ≤ listMax (cs.map WTree.depth) :=
              le_listMax (List.mem_map.mpr ⟨c, hc, rfl⟩)
            rw [WTree.depth_node] at hU1
            have hdc : 1 ≤ c.depth := by rw [hc_eq]; simp
            omega
      have hlen_eq : (WTree.node cs).leafList.length = cs.length := by
        rw [WTree.leafList_node]
        have haux : ∀ l : List (WTree (Fin (k ^ 4))),
            (∀ c ∈ l, ∃ i : Fin (k ^ 4), c = .leaf i) →
            (l.map WTree.leafList).flatten.length = l.length := fun l hl => by
          induction l with
          | nil => simp
          | cons a l' ihl =>
              obtain ⟨i, rfl⟩ := hl a List.mem_cons_self
              simp [WTree.leafList_leaf, ihl fun x hx => hl x (List.mem_cons_of_mem _ hx)]
        exact haux cs hcs_leaf
      have hsum_half : (cs.length : ℚ) * (1 / 2 : ℚ) ≤ (cs.map fun c => |c.sumVal α|).sum := by
        have haux : ∀ l : List (WTree (Fin (k ^ 4))),
            (∀ c ∈ l, ∃ i : Fin (k ^ 4), c = .leaf i) →
            (l.length : ℚ) * (1 / 2 : ℚ) ≤ (l.map fun c => |c.sumVal α|).sum := fun l hl => by
          induction l with
          | nil => simp
          | cons a l' ihl =>
              obtain ⟨i, rfl⟩ := hl a List.mem_cons_self
              have ih' := ihl fun x hx => hl x (List.mem_cons_of_mem _ hx)
              have hi := (hα_ge_half i).le
              simp only [List.length_cons, List.map_cons, List.sum_cons, WTree.sumVal_leaf]
              push_cast; linarith
        exact haux cs hcs_leaf
      have hnb_ge : (cs.map fun c => |c.sumVal α|).sum ≤ (WTree.node cs).nodeBias α := by
        rw [WTree.nodeBias_node]; exact le_max_left _ _
      have hlen_lt : ((WTree.node cs).leafList.length : ℚ) < (k : ℚ) / 2 := by
        rw [hlen_eq]; linarith
      set pU := prop25PList q (WTree.node cs).leafList
      by_cases hp0 : pU = 0
      · rw [hp0]; positivity
      · have hp_pos : (0 : ℚ) < (pU : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hp0
        have hp_le_len : (pU : ℚ) ≤ ((WTree.node cs).leafList.length : ℚ) := by
          exact_mod_cast (by have := prop25_len_split q (WTree.node cs).leafList; omega :
            pU ≤ (WTree.node cs).leafList.length)
        have hp_lt_k2 : (pU : ℚ) < (k : ℚ) / 2 := hp_le_len.trans_lt hlen_lt
        set step : ℚ := 1 / (k : ℚ) - 1 / (2 * (k : ℚ) ^ 3)
        have hstep_lo : 1 / (2 * (k : ℚ)) ≤ step := by
          dsimp only [step]
          have hk2 : 4 ≤ (k : ℚ) ^ 2 := by nlinarith
          have hk3_gt : (k : ℚ) ≤ 2 * (k : ℚ) ^ 3 := by nlinarith
          have hd : 1 / (2 * (k : ℚ)) + 1 / (2 * (k : ℚ) ^ 3) ≤ 1 / (k : ℚ) := by
            rw [← sub_nonneg]; field_simp; linarith
          linarith
        have hstep_hi : step < 1 / (k : ℚ) := by
          dsimp only [step]; linarith [show 0 < 1 / (2 * (k : ℚ) ^ 3) by positivity]
        set δU : ℚ := (pU : ℚ) * step
        have hδ_pos : 0 < δU := mul_pos hp_pos (lt_of_lt_of_le (by positivity) hstep_lo)
        have hδ_half : δU < 1 / 2 := by
          have h1 : (pU : ℚ) * step < ((k : ℚ) / 2) * (1 / (k : ℚ)) :=
            mul_lt_mul' hp_lt_k2.le hstep_hi (lt_of_lt_of_le (by positivity) hstep_lo).le
              (by positivity : (0 : ℚ) < (k : ℚ) / 2)
          have hk_div : ((k : ℚ) / 2) * (1 / (k : ℚ)) = 1 / 2 := by field_simp
          linarith
        have hδ_sum : δU ≤ |(WTree.node cs).sumVal α| := by
          have h1 := abs_int_sub_small_frac
            (M := (pU : ℤ) - (prop25MList q (WTree.node cs).leafList : ℤ)) hδ_pos hδ_half
          have hsv : (WTree.node cs).sumVal α =
              (((pU : ℤ) - (prop25MList q (WTree.node cs).leafList : ℤ) : ℤ) : ℚ) - δU := by
            rw [hsumVal_formula (WTree.node cs)]
            dsimp only [δU, step, pU]; push_cast; ring
          rw [← hsv] at h1
          exact h1
        have hpk : (pU : ℚ) / (2 * (k : ℚ)) ≤ |(WTree.node cs).sumVal α| :=
          (show (pU : ℚ) / (2 * (k : ℚ)) ≤ δU by
            rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hstep_lo hp_pos.le).trans hδ_sum
        rw [div_le_iff₀ (by positivity : (0 : ℚ) < 2 * (k : ℚ))] at hpk
        linarith

private theorem prop25_depth2_bound {k : Nat} (hk3 : 3 ≤ k) (q : Nat) (α : Fin (k ^ 4) → ℚ)
    (hα_ge_half : ∀ i : Fin (k ^ 4), (1 / 2 : ℚ) < |α i|)
    (hsumVal_formula : ∀ U : WTree (Fin (k ^ 4)),
      U.sumVal α = ((prop25PList q U.leafList : ℤ) - (prop25MList q U.leafList : ℤ) : ℚ) -
        (prop25PList q U.leafList : ℚ) * (1 / (k : ℚ) - 1 / (2 * (k : ℚ) ^ 3)))
    (C : WTree (Fin (k ^ 4))) (hNE : C.NonEmptyChildren) (hC2 : C.depth ≤ 2)
    (hCnb : C.nodeBias α < (k : ℚ) / 4) :
    (prop25PList q C.leafList : ℚ) ≤ 2 * (k : ℚ) ^ 3 * |C.sumVal α| := by
  have hk3_q : (3 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk3
  have hk_pos : (0 : ℚ) < (k : ℚ) := by linarith
  cases hC : C with
  | leaf i =>
      have hp1 : prop25PList q (WTree.leaf i).leafList ≤ 1 := by
        rw [WTree.leafList_leaf]; dsimp only [prop25PList]
        exact (List.length_filter_le _ [i]).trans (by simp)
      have h1 : ((prop25PList q (WTree.leaf i).leafList : Nat) : ℚ) ≤ 1 := by exact_mod_cast hp1
      have hk_cube : (1 : ℚ) ≤ (k : ℚ) ^ 3 := by
        have : (4 : ℚ) ≤ (k : ℚ) ^ 2 := by nlinarith
        nlinarith
      have hge := (hα_ge_half i).le
      have h2k' : (1 : ℚ) ≤ 2 * (k : ℚ) ^ 3 * |(WTree.leaf i).sumVal α| := by
        simp only [WTree.sumVal_leaf]; nlinarith
      exact h1.trans h2k'
  | node us =>
      rw [hC] at hNE hC2 hCnb
      rw [WTree.nonEmptyChildren_node] at hNE
      have hu_bnd : ∀ u ∈ us, (prop25PList q u.leafList : ℚ) ≤ 2 * (k : ℚ) * |u.sumVal α| :=
        fun u hu => by
          have hu1 : u.depth ≤ 1 := by
            have hm : u.depth ≤ listMax (us.map WTree.depth) :=
              le_listMax (List.mem_map.mpr ⟨u, hu, rfl⟩)
            rw [WTree.depth_node] at hC2; omega
          have hunb : u.nodeBias α < (k : ℚ) / 4 := by
            have hle : u.nodeBias α ≤ (WTree.node us).nodeBias α := by
              rw [WTree.nodeBias_node]
              exact le_max_of_le_right (le_listMaxQ (List.mem_map.mpr ⟨u, hu, rfl⟩))
            exact hle.trans_lt hCnb
          exact prop25_depth1_bound hk3 q α hα_ge_half hsumVal_formula u (hNE.2 u hu) hu1 hunb
      have hp_sum_u : ((us.map fun u => prop25PList q u.leafList).sum : ℚ) ≤
          2 * (k : ℚ) * (us.map fun u => |u.sumVal α|).sum := by
        have haux : ∀ l : List (WTree (Fin (k ^ 4))),
            (∀ u ∈ l, (prop25PList q u.leafList : ℚ) ≤ 2 * (k : ℚ) * |u.sumVal α|) →
            ((l.map fun u => prop25PList q u.leafList).sum : ℚ) ≤
              2 * (k : ℚ) * (l.map fun u => |u.sumVal α|).sum := fun l hl => by
          induction l with
          | nil => simp
          | cons a l' ihl =>
              have h1 := hl a List.mem_cons_self
              have h2 := ihl fun x hx => hl x (List.mem_cons_of_mem _ hx)
              simp only [List.map_cons, List.sum_cons]; push_cast at h2 ⊢; linarith
        exact haux us hu_bnd
      have hp_C_lt : (prop25PList q (WTree.node us).leafList : ℚ) < (k : ℚ) ^ 2 / 2 := by
        rw [WTree.leafList_node, prop25_pList_flatten]
        have hnb_ge : (us.map fun u => |u.sumVal α|).sum ≤ (WTree.node us).nodeBias α := by
          rw [WTree.nodeBias_node]; exact le_max_left _ _
        have hmul : 2 * (k : ℚ) * (us.map fun u => |u.sumVal α|).sum <
            2 * (k : ℚ) * ((k : ℚ) / 4) :=
          mul_lt_mul_of_pos_left (hnb_ge.trans_lt hCnb) (by positivity)
        have heq_k2 : 2 * (k : ℚ) * ((k : ℚ) / 4) = (k : ℚ) ^ 2 / 2 := by ring
        rw [heq_k2] at hmul
        exact hp_sum_u.trans_lt hmul
      set pC := prop25PList q (WTree.node us).leafList
      set mC := prop25MList q (WTree.node us).leafList
      by_cases hp0 : pC = 0
      · rw [hp0]; positivity
      · have hp_pos : (0 : ℚ) < (pC : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hp0
        set δ₂ : ℚ := (pC : ℚ) / (2 * (k : ℚ) ^ 2)
        have hδ2_pos : 0 < δ₂ := div_pos hp_pos (by positivity)
        have hδ2_half : δ₂ < 1 / 2 := by
          dsimp only [δ₂]
          rw [div_lt_iff₀ (by positivity : (0 : ℚ) < 2 * (k : ℚ) ^ 2)]
          linarith
        have hk_sum_eq : (k : ℚ) * (WTree.node us).sumVal α =
            (((k : ℤ) * (pC : ℤ) - (k : ℤ) * (mC : ℤ) - (pC : ℤ) : ℤ) : ℚ) + δ₂ := by
          rw [hsumVal_formula (WTree.node us)]
          dsimp only [pC, mC, δ₂]; push_cast; field_simp; ring
        have hδ2_le : δ₂ ≤ (k : ℚ) * |(WTree.node us).sumVal α| := by
          have h1 := abs_int_add_small_frac
            (M := (k : ℤ) * (pC : ℤ) - (k : ℤ) * (mC : ℤ) - (pC : ℤ)) hδ2_pos hδ2_half
          rw [← hk_sum_eq, abs_mul, abs_of_pos hk_pos] at h1
          exact h1
        dsimp only [δ₂] at hδ2_le
        rw [div_le_iff₀ (by positivity : (0 : ℚ) < 2 * (k : ℚ) ^ 2)] at hδ2_le
        calc (pC : ℚ) ≤ (k : ℚ) * |(WTree.node us).sumVal α| * (2 * (k : ℚ) ^ 2) := hδ2_le
          _ = 2 * (k : ℚ) ^ 3 * |(WTree.node us).sumVal α| := by ring

/-- **`Proposition 25` (`lst22_prop25_depth3_nodebias_lb`, Optimal Quartic Depth-3 Lower Bound,
`[E-TR22-5]`):**
For every `k ≥ 2` (so `d' = k^4 ≥ 16`), `prop25Word k hk` satisfies `|α i| ≤ 1`, `|∑ i, α i| ≤ 1`,
and every valid depth-`≤ 3` tree covering `Fin (k^4)` has node bias at least `k / 4 = d'^{1/4} / 4`,
hence `(k : ℚ) / 4 ≤ nodeBiasDelta 3 (prop25Word k hk)`. -/
theorem lst22_prop25_depth3_nodebias_lb (k : Nat) (hk : 2 ≤ k) :
    (∀ i : Fin (k ^ 4), |prop25Word k hk i| ≤ 1) ∧
    |∑ i : Fin (k ^ 4), prop25Word k hk i| ≤ 1 ∧
    (∀ T : WTree (Fin (k ^ 4)), T.ValidOn Finset.univ → T.depth ≤ 3 →
      (k : ℚ) / 4 ≤ T.nodeBias (prop25Word k hk)) ∧
    (k : ℚ) / 4 ≤ nodeBiasDelta 3 (prop25Word k hk) := by
  classical
  set α := prop25Word k hk
  set s_step : ℚ := 2 - 1 / (k : ℚ) + 1 / (2 * (k : ℚ) ^ 3)
  set a_pos : ℚ := 1 - 1 / (k : ℚ) + 1 / (2 * (k : ℚ) ^ 3)
  set r : ℚ := ((k ^ 4 : Nat) : ℚ) / s_step + 1 / 2
  set q : Nat := qFloor r
  have hk_q : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  have hk_pos : (0 : ℚ) < (k : ℚ) := by linarith
  have hk3_pos : (0 : ℚ) < 2 * (k : ℚ) ^ 3 := by positivity
  have hs_lo : (3 / 2 : ℚ) < s_step := by
    have h1k : 1 / (k : ℚ) ≤ 1 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hk_q
    have hdel : 0 < 1 / (2 * (k : ℚ) ^ 3) := by positivity
    dsimp only [s_step]; linarith
  have hs_lt2 : s_step < 2 := by
    dsimp only [s_step]
    have hk2 : 4 ≤ (k : ℚ) ^ 2 := by nlinarith
    have hk3_gt : (k : ℚ) < 2 * (k : ℚ) ^ 3 := by nlinarith
    have hcmp : 1 / (2 * (k : ℚ) ^ 3) < 1 / (k : ℚ) := by
      rw [div_lt_div_iff₀ hk3_pos hk_pos]; linarith
    linarith
  have ha_ge_half : (1 / 2 : ℚ) < a_pos := by dsimp only [a_pos, s_step] at hs_lo ⊢; linarith
  have ha_lt1 : a_pos < 1 := by dsimp only [a_pos, s_step] at hs_lt2 ⊢; linarith
  have hbnd : ∀ i : Fin (k ^ 4), |α i| ≤ 1 := fun i => by
    dsimp only [α, prop25Word]
    split_ifs <;> [exact (abs_le.mpr ⟨by linarith, by linarith⟩); simp]
  have hα_ge_half : ∀ i : Fin (k ^ 4), (1 / 2 : ℚ) < |α i| := fun i => by
    dsimp only [α, prop25Word]
    split_ifs
    · rw [abs_of_pos (by linarith)]; exact ha_ge_half
    · norm_num
  have hr_nn : 0 ≤ r := by dsimp only [r]; positivity
  have hq_le_r : (q : ℚ) ≤ r := qFloor_le hr_nn
  have hr_lt_q1 : r < (q : ℚ) + 1 := lt_qFloor_add_one hr_nn
  have h16_nat : 16 ≤ k ^ 4 := le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_left hk 4)
  have hq_le : q ≤ k ^ 4 := by
    have hr_lt : r < (k : ℚ) ^ 4 := by
      have hdiv : ((k ^ 4 : Nat) : ℚ) / s_step < (k : ℚ) ^ 4 / (3 / 2 : ℚ) :=
        div_lt_div_of_pos_left (by positivity) (by positivity) hs_lo
      have h16 : (16 : ℚ) ≤ (k : ℚ) ^ 4 := by exact_mod_cast h16_nat
      dsimp only [r]; push_cast at hdiv ⊢; linarith
    have : (q : ℚ) ≤ ((k ^ 4 : Nat) : ℚ) := by push_cast; linarith
    exact_mod_cast this
  have hq_lo : (k : ℚ) ^ 4 / 2 < (q : ℚ) := by
    have hhalf_lt : (k : ℚ) ^ 4 / 2 + 1 / 2 < ((k ^ 4 : Nat) : ℚ) / s_step := by
      rw [lt_div_iff₀ (by linarith : (0 : ℚ) < s_step)]
      have hs_eq : s_step = (4 * (k : ℚ) ^ 3 - 2 * (k : ℚ) ^ 2 + 1) / (2 * (k : ℚ) ^ 3) := by
        dsimp only [s_step]; field_simp; ring
      rw [hs_eq, mul_div_assoc', div_lt_iff₀ hk3_pos]
      have hk2 : 4 ≤ (k : ℚ) ^ 2 := by nlinarith
      have hk3_2 : 2 * (k : ℚ) ^ 2 ≤ (k : ℚ) ^ 3 := by nlinarith
      have hk4_6 : 4 * (k : ℚ) ^ 4 ≤ (k : ℚ) ^ 6 := by
        have : (k : ℚ) ^ 6 = (k : ℚ) ^ 4 * (k : ℚ) ^ 2 := by ring
        nlinarith [show (0 : ℚ) ≤ (k : ℚ) ^ 4 by positivity]
      have hk6_3 : 8 * (k : ℚ) ^ 3 ≤ (k : ℚ) ^ 6 := by
        have : (k : ℚ) ^ 6 = (k : ℚ) ^ 3 * (k : ℚ) ^ 3 := by ring
        have : (8 : ℚ) ≤ (k : ℚ) ^ 3 := by nlinarith
        nlinarith
      have hpoly : 4 * (k : ℚ) ^ 3 <
          2 * (k : ℚ) ^ 6 - (k : ℚ) ^ 4 - 2 * (k : ℚ) ^ 3 + 2 * (k : ℚ) ^ 2 - 1 := by
        linarith
      push_cast; nlinarith
    dsimp only [r] at hr_lt_q1; linarith
  let P_set := (Finset.univ : Finset (Fin (k ^ 4))).filter fun i => i.val < q
  have hP_card : P_set.card = q := by
    let f : Fin q → Fin (k ^ 4) := fun j => ⟨j.val, lt_of_lt_of_le j.isLt hq_le⟩
    have hf_inj : Function.Injective f := fun _ _ h => Fin.ext (by dsimp only [f] at h; exact Fin.mk.inj h)
    have hmap : (Finset.univ : Finset (Fin q)).image f = P_set := by
      ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, P_set, f]
      constructor
      · rintro ⟨j, rfl⟩; exact j.isLt
      · intro hi; exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
    rw [← hmap, Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  have hsum_le1 : |∑ i : Fin (k ^ 4), α i| ≤ 1 := by
    let Q_set := (Finset.univ : Finset (Fin (k ^ 4))).filter fun i => q ≤ i.val
    have hdisj : Disjoint P_set Q_set := by
      rw [Finset.disjoint_left]; intro i h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hcov : P_set ∪ Q_set = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, P_set, Q_set]
      exact iff_true_intro (Nat.lt_or_ge i.val q)
    have hQ_card : Q_set.card = k ^ 4 - q := by
      have hc : P_set.card + Q_set.card = k ^ 4 := by
        rw [← Finset.card_union_of_disjoint hdisj, hcov, Finset.card_fin]
      omega
    have hsum_eq : ∑ i : Fin (k ^ 4), α i = (q : ℚ) * s_step - (k : ℚ) ^ 4 := by
      rw [← hcov, Finset.sum_union hdisj]
      have hP_s : ∑ i ∈ P_set, α i = (q : ℚ) * a_pos := by
        have : ∀ i ∈ P_set, α i = a_pos := fun i hi =>
          prop25Word_pos hk (Finset.mem_filter.mp hi).2
        rw [Finset.sum_congr rfl this, Finset.sum_const, hP_card, nsmul_eq_mul]
      have hQ_s : ∑ i ∈ Q_set, α i = ((k ^ 4 - q : Nat) : ℚ) * (-1) := by
        have : ∀ i ∈ Q_set, α i = -1 := fun i hi =>
          prop25Word_neg hk (not_lt.mpr (Finset.mem_filter.mp hi).2)
        rw [Finset.sum_congr rfl this, Finset.sum_const, hQ_card, nsmul_eq_mul]
      rw [hP_s, hQ_s, Nat.cast_sub hq_le]; dsimp only [a_pos, s_step]; push_cast; ring
    rw [hsum_eq]
    have hdiv_s : ((k ^ 4 : Nat) : ℚ) / s_step * s_step = (k : ℚ) ^ 4 := by
      push_cast; exact div_mul_cancel₀ _ (by linarith : s_step ≠ 0)
    have hdif_le : (q : ℚ) * s_step - (k : ℚ) ^ 4 ≤ 1 := by
      have h := mul_le_mul_of_nonneg_right hq_le_r (by linarith : 0 ≤ s_step)
      dsimp only [r] at h; rw [add_mul, hdiv_s] at h; linarith
    have hdif_ge : -1 ≤ (q : ℚ) * s_step - (k : ℚ) ^ 4 := by
      have h := mul_lt_mul_of_pos_right hr_lt_q1 (by linarith : 0 < s_step)
      dsimp only [r] at h; rw [add_mul, add_mul, hdiv_s] at h; linarith
    exact abs_le.mpr ⟨hdif_ge, hdif_le⟩
  have htree_lb : ∀ T : WTree (Fin (k ^ 4)), T.ValidOn Finset.univ → T.depth ≤ 3 →
      (k : ℚ) / 4 ≤ T.nodeBias α := by
    intro T hVT hDT
    by_contra hlt
    have hT_lt : T.nodeBias α < (k : ℚ) / 4 := lt_of_not_ge hlt
    have hnot_leaf : ∀ {U : WTree (Fin (k ^ 4))}, U.ValidOn Finset.univ → 1 ≤ U.depth := by
      intro U hVU
      cases hU : U with
      | leaf i =>
          exfalso
          have hls := hVU.2.2
          rw [hU, WTree.leafList_leaf, List.toFinset_cons, List.toFinset_nil] at hls
          have hc := congrArg Finset.card hls
          simp at hc
          have := h16_nat; omega
      | node _ => simp
    have hge_half_of_node : ∀ U : WTree (Fin (k ^ 4)), U.NonEmptyChildren → 1 ≤ U.depth →
        (1 / 2 : ℚ) < U.nodeBias α := by
      intro U
      induction U using WTree.ind with
      | leaf _ => intro _ hD; simp at hD
      | node cs ih =>
          intro hNE _
          rw [WTree.nonEmptyChildren_node] at hNE
          rcases cs with _ | ⟨c₀, cs'⟩
          · exact absurd rfl hNE.1
          · cases hc₀ : c₀ with
            | leaf i =>
                rw [WTree.nodeBias_node]
                refine lt_of_lt_of_le (hα_ge_half i) (le_max_of_le_left ?_)
                calc |α i| = |(WTree.leaf i).sumVal α| := by simp
                  _ ≤ ((WTree.leaf i :: cs').map fun c => |c.sumVal α|).sum := by
                      simp only [List.map_cons, List.sum_cons]
                      exact le_add_of_nonneg_right
                        (List.sum_nonneg fun y hy => by
                          rcases List.mem_map.mp hy with ⟨u, _, rfl⟩; exact abs_nonneg _)
            | node _ =>
                have hlt_c := ih c₀ List.mem_cons_self
                  (hNE.2 c₀ List.mem_cons_self) (by rw [hc₀]; simp)
                rw [WTree.nodeBias_node]
                exact lt_of_lt_of_le hlt_c (le_max_of_le_right
                  (le_listMaxQ (List.mem_map.mpr ⟨c₀, List.mem_cons.mpr (Or.inl hc₀), rfl⟩)))
    by_cases hk2 : k = 2
    · subst hk2; exact absurd (hge_half_of_node T hVT.1 (hnot_leaf hVT)) (by linarith)
    · have hk3 : 3 ≤ k := by omega
      have hsumVal_formula : ∀ U : WTree (Fin (k ^ 4)),
          U.sumVal α = ((prop25PList q U.leafList : ℤ) - (prop25MList q U.leafList : ℤ) : ℚ) -
            (prop25PList q U.leafList : ℚ) * (1 / (k : ℚ) - 1 / (2 * (k : ℚ) ^ 3)) := by
        intro U
        rw [WTree.sumVal_eq_leafList_sum]
        induction U.leafList with
        | nil => simp [prop25PList, prop25MList]
        | cons x xs ih =>
            simp only [List.map_cons, List.sum_cons] at ih ⊢; rw [ih]
            by_cases hxq : x.val < q
            · have hxq2 : ¬ q ≤ x.val := by omega
              have hx_eq : α x = 1 - 1 / (k : ℚ) + 1 / (2 * (k : ℚ) ^ 3) := prop25Word_pos hk hxq
              have hp : prop25PList q (x :: xs) = prop25PList q xs + 1 := by
                dsimp only [prop25PList]; rw [List.filter_cons]; simp [hxq]
              have hm : prop25MList q (x :: xs) = prop25MList q xs := by
                dsimp only [prop25MList]; rw [List.filter_cons]; simp [hxq2]
              rw [hp, hm, hx_eq]; push_cast; ring
            · have hxq2 : q ≤ x.val := by omega
              have hx_eq : α x = -1 := prop25Word_neg hk hxq
              have hp : prop25PList q (x :: xs) = prop25PList q xs := by
                dsimp only [prop25PList]; rw [List.filter_cons]; simp [hxq]
              have hm : prop25MList q (x :: xs) = prop25MList q xs + 1 := by
                dsimp only [prop25MList]; rw [List.filter_cons]; simp [hxq2]
              rw [hp, hm, hx_eq]; push_cast; ring
      have hT1 := hnot_leaf hVT
      cases hT : T with
      | leaf _ => simp [hT] at hT1
      | node cs =>
          have hc_bnd : ∀ c ∈ cs, (prop25PList q c.leafList : ℚ) ≤ 2 * (k : ℚ) ^ 3 * |c.sumVal α| :=
            fun c hc => by
              have hVT_ne := hVT.1
              rw [hT, WTree.nonEmptyChildren_node] at hVT_ne
              have hc2 : c.depth ≤ 2 := by
                have hm : c.depth ≤ listMax (cs.map WTree.depth) :=
                  le_listMax (List.mem_map.mpr ⟨c, hc, rfl⟩)
                rw [hT, WTree.depth_node] at hDT; omega
              have hcnb : c.nodeBias α < (k : ℚ) / 4 := by
                have hle : c.nodeBias α ≤ T.nodeBias α := by
                  rw [hT, WTree.nodeBias_node]
                  exact le_max_of_le_right (le_listMaxQ (List.mem_map.mpr ⟨c, hc, rfl⟩))
                exact hle.trans_lt hT_lt
              exact prop25_depth2_bound hk3 q α hα_ge_half hsumVal_formula c (hVT_ne.2 c hc) hc2 hcnb
          have hp_T_lt : (prop25PList q T.leafList : ℚ) < (k : ℚ) ^ 4 / 2 := by
            rw [hT, WTree.leafList_node, prop25_pList_flatten]
            have hp_sum_c : ((cs.map fun c => prop25PList q c.leafList).sum : ℚ) ≤
                2 * (k : ℚ) ^ 3 * (cs.map fun c => |c.sumVal α|).sum := by
              have haux : ∀ l : List (WTree (Fin (k ^ 4))),
                  (∀ c ∈ l, (prop25PList q c.leafList : ℚ) ≤ 2 * (k : ℚ) ^ 3 * |c.sumVal α|) →
                  ((l.map fun c => prop25PList q c.leafList).sum : ℚ) ≤
                    2 * (k : ℚ) ^ 3 * (l.map fun c => |c.sumVal α|).sum := fun l hl => by
                induction l with
                | nil => simp
                | cons a l' ihl =>
                    have h1 := hl a List.mem_cons_self
                    have h2 := ihl fun x hx => hl x (List.mem_cons_of_mem _ hx)
                    simp only [List.map_cons, List.sum_cons]; push_cast at h2 ⊢; linarith
              exact haux cs hc_bnd
            have hnb_ge : (cs.map fun c => |c.sumVal α|).sum ≤ T.nodeBias α := by
              rw [hT, WTree.nodeBias_node]; exact le_max_left _ _
            have hmul : 2 * (k : ℚ) ^ 3 * (cs.map fun c => |c.sumVal α|).sum <
                2 * (k : ℚ) ^ 3 * ((k : ℚ) / 4) :=
              mul_lt_mul_of_pos_left (hnb_ge.trans_lt hT_lt) (by positivity)
            have heq_k4 : 2 * (k : ℚ) ^ 3 * ((k : ℚ) / 4) = (k : ℚ) ^ 4 / 2 := by ring
            rw [heq_k4] at hmul
            exact hp_sum_c.trans_lt hmul
          have hp_T_eq_q : prop25PList q T.leafList = q := by
            have hnd : (T.leafList.filter (fun i => decide (i.val < q))).Nodup := hVT.2.1.filter _
            have hto : (T.leafList.filter (fun i => decide (i.val < q))).toFinset = P_set := by
              ext i
              have him : i ∈ T.leafList ↔ i ∈ (Finset.univ : Finset (Fin (k ^ 4))) := by
                rw [← hVT.2.2, List.mem_toFinset]
              simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
                Finset.mem_filter, Finset.mem_univ, true_and, P_set, him]
            dsimp only [prop25PList]
            rw [← List.toFinset_card_of_nodup hnd, hto, hP_card]
          exact absurd (hp_T_eq_q ▸ hp_T_lt) (not_lt_of_gt hq_lo)
  exact ⟨hbnd, hsum_le1, htree_lb, by
    obtain ⟨T, hVT, hEq⟩ := exists_tree_eq_nodeBiasDelta (Δ := 3)
      (Nat.pos_of_ne_zero (by have := h16_nat; omega)) (by decide) α
    rw [← hEq]
    exact htree_lb T hVT.1 hVT.2.2.2⟩

/-- Integer-scaled `Proposition 25` word signature `2 · k^3 · prop25Word k hk : WordSig (k^4)`. -/
noncomputable def prop25IntWord (k : Nat) (_hk : 2 ≤ k) : WordSig (k ^ 4) :=
  let s_step : ℚ := 2 - 1 / (k : ℚ) + 1 / (2 * (k : ℚ) ^ 3)
  let q : Nat := qFloor (((k ^ 4 : Nat) : ℚ) / s_step + 1 / 2)
  fun i => if i.val < q then 2 * (k : ℤ) ^ 3 - 2 * (k : ℤ) ^ 2 + 1 else -(2 * (k : ℤ) ^ 3)

/-- `prop25IntWord k hk` is nonzero on every index (`IsNonzeroWord`) and scales `prop25Word k hk`
by `2 · k^3`, so any valid depth-`≤ 3` tree has `natPathBias ≥ k^4 / 2 - 2 · k^3`. -/
theorem lst22_prop25_intWord_spec (k : Nat) (hk : 2 ≤ k) :
    IsNonzeroWord (prop25IntWord k hk) ∧
    (∀ i : Fin (k ^ 4), ((prop25IntWord k hk i : ℤ) : ℚ) = (2 * (k : ℚ) ^ 3) * prop25Word k hk i) ∧
    (∀ Tstar : WTree (Fin (k ^ 4)), Tstar.ValidOn Finset.univ → Tstar.depth ≤ 3 →
      (k : ℚ) ^ 4 / 2 - 2 * (k : ℚ) ^ 3 ≤ (Tstar.natPathBias (prop25IntWord k hk) : ℚ)) := by
  have hnz : IsNonzeroWord (prop25IntWord k hk) := fun i => by
    dsimp only [prop25IntWord]
    have hk_z : (2 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
    have hk2_z : 2 * (k : ℤ) ≤ (k : ℤ) ^ 2 := by nlinarith
    have hk3_z : 2 * (k : ℤ) ^ 2 ≤ (k : ℤ) ^ 3 := by nlinarith
    have hk3_pos : (8 : ℤ) ≤ (k : ℤ) ^ 3 := by nlinarith
    split_ifs <;> linarith
  have hscale : ∀ i : Fin (k ^ 4),
      ((prop25IntWord k hk i : ℤ) : ℚ) = (2 * (k : ℚ) ^ 3) * prop25Word k hk i := fun i => by
    dsimp only [prop25IntWord, prop25Word]
    have hk_pos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (by omega : 0 < k)
    split_ifs <;> push_cast <;> field_simp
  have hlhs := lst22_prop25_depth3_nodebias_lb k hk
  refine ⟨hnz, hscale, fun Tstar hVT hDT => ?_⟩
  have hnb_eq : ∀ U : WTree (Fin (k ^ 4)),
      U.sumVal (fun i => ((prop25IntWord k hk i : ℤ) : ℚ)) =
        (2 * (k : ℚ) ^ 3) * U.sumVal (prop25Word k hk) := fun U => by
    induction U using WTree.ind with
    | leaf i => simp [hscale i]
    | node cs ih =>
        simp only [WTree.sumVal_node]
        have haux : ∀ l : List (WTree (Fin (k ^ 4))),
            (∀ c ∈ l, c.sumVal (fun i => ((prop25IntWord k hk i : ℤ) : ℚ)) =
              (2 * (k : ℚ) ^ 3) * c.sumVal (prop25Word k hk)) →
            (l.map (WTree.sumVal (fun i => ((prop25IntWord k hk i : ℤ) : ℚ)))).sum =
              (2 * (k : ℚ) ^ 3) * (l.map (WTree.sumVal (prop25Word k hk))).sum := fun l hl => by
          induction l with
          | nil => simp
          | cons a l' ihl =>
              have h1 := hl a List.mem_cons_self
              have h2 := ihl fun x hx => hl x (List.mem_cons_of_mem _ hx)
              simp only [List.map_cons, List.sum_cons, h1, h2]; ring
        exact haux cs ih
  have hnb_sc : Tstar.nodeBias (fun i => ((prop25IntWord k hk i : ℤ) : ℚ)) =
      (2 * (k : ℚ) ^ 3) * Tstar.nodeBias (prop25Word k hk) := by
    have hk23 : 0 ≤ 2 * (k : ℚ) ^ 3 := by positivity
    have haux : ∀ U : WTree (Fin (k ^ 4)),
        U.nodeBias (fun i => ((prop25IntWord k hk i : ℤ) : ℚ)) =
          (2 * (k : ℚ) ^ 3) * U.nodeBias (prop25Word k hk) := fun U => by
      induction U using WTree.ind with
      | leaf _ => simp [WTree.nodeBias_leaf]
      | node cs ih =>
          rw [WTree.nodeBias_node, WTree.nodeBias_node]
          have hsum_eq : (cs.map fun c =>
              |c.sumVal (fun i => ((prop25IntWord k hk i : ℤ) : ℚ))|).sum =
              (2 * (k : ℚ) ^ 3) * (cs.map fun c => |c.sumVal (prop25Word k hk)|).sum := by
            have h1 : ∀ l : List (WTree (Fin (k ^ 4))),
                (l.map fun c => |c.sumVal (fun i => ((prop25IntWord k hk i : ℤ) : ℚ))|).sum =
                  (2 * (k : ℚ) ^ 3) * (l.map fun c => |c.sumVal (prop25Word k hk)|).sum := fun l => by
              induction l with
              | nil => simp
              | cons a l' ihl =>
                  simp only [List.map_cons, List.sum_cons, hnb_eq a, abs_mul, abs_of_nonneg hk23, ihl]
                  ring
            exact h1 cs
          have hmax_eq : listMaxQ (cs.map (WTree.nodeBias
              (fun i => ((prop25IntWord k hk i : ℤ) : ℚ)))) =
              (2 * (k : ℚ) ^ 3) * listMaxQ (cs.map (WTree.nodeBias (prop25Word k hk))) := by
            have h1 : ∀ l : List (WTree (Fin (k ^ 4))),
                (∀ c ∈ l, c.nodeBias (fun i => ((prop25IntWord k hk i : ℤ) : ℚ)) =
                  (2 * (k : ℚ) ^ 3) * c.nodeBias (prop25Word k hk)) →
                listMaxQ (l.map (WTree.nodeBias (fun i => ((prop25IntWord k hk i : ℤ) : ℚ)))) =
                  (2 * (k : ℚ) ^ 3) * listMaxQ (l.map (WTree.nodeBias (prop25Word k hk))) := fun l hl => by
              induction l with
              | nil => simp [listMaxQ]
              | cons a l' ihl =>
                  simp only [List.map_cons, listMaxQ, hl a List.mem_cons_self,
                    ihl fun x hx => hl x (List.mem_cons_of_mem _ hx), mul_max_of_nonneg _ _ hk23]
            exact h1 cs ih
          rw [hsum_eq, hmax_eq, mul_max_of_nonneg _ _ hk23]
    exact haux Tstar
  have hd_ge1 : 1 ≤ Tstar.depth := by
    cases hT : Tstar with
    | leaf _ =>
        exfalso; have hls := hVT.2.2
        rw [hT, WTree.leafList_leaf, List.toFinset_cons, List.toFinset_nil] at hls
        have hc := congrArg Finset.card hls
        simp at hc
        have h16_nat : 16 ≤ k ^ 4 := le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_left hk 4)
        omega
    | node _ => simp
  have h17 := (lst22_prop17_tree_nodeBias_equiv (fun i => ((prop25IntWord k hk i : ℤ) : ℚ))
    hd_ge1 hDT).1
  have hsum_T : Tstar.sumVal (fun i => ((prop25IntWord k hk i : ℤ) : ℚ)) =
      (2 * (k : ℚ) ^ 3) * ∑ i : Fin (k ^ 4), prop25Word k hk i := by
    rw [hnb_eq Tstar, WTree.sumVal_eq_leafList_sum, ← List.sum_toFinset _ hVT.2.1, hVT.2.2]
  have hsum_abs : |Tstar.sumVal (fun i => ((prop25IntWord k hk i : ℤ) : ℚ))| ≤ 2 * (k : ℚ) ^ 3 := by
    rw [hsum_T, abs_mul, abs_of_nonneg (by positivity)]
    calc (2 * (k : ℚ) ^ 3) * |∑ i : Fin (k ^ 4), prop25Word k hk i|
        ≤ (2 * (k : ℚ) ^ 3) * 1 := mul_le_mul_of_nonneg_left hlhs.2.1 (by positivity)
      _ = 2 * (k : ℚ) ^ 3 := mul_one _
  have hlb_nb := mul_le_mul_of_nonneg_left (hlhs.2.2.1 Tstar hVT hDT)
    (by positivity : 0 ≤ 2 * (k : ℚ) ^ 3)
  rw [← hnb_sc] at hlb_nb
  rw [← WTree.natPathBias_cast] at h17
  linarith

/-- **`Theorem 4` (`lst22_theorem4_optimal_depth3`, Sharp `max Treebias_3(W) = Θ(d^{1/4})` &
`N^{Ω(d^{1/4})}` Depth-3 `IMM` Separation):**
Combines `Theorem 23` (`Nodebias_3 ≤ 65536 · d^{1/4}`) and `Proposition 25` (`Nodebias_3 ≥ d'^{1/4}/4`
at `d' = k^4`) with `lst22_prop25_intWord_spec`, `lst22_lemma7_imm_setMultilin_lb`,
`lst22_lemma7_imm_constDepth_lb`, and `BDS22RelativeRankBarrierCore.bds22_theorem2_setMultilin_lb`. -/
theorem lst22_theorem4_optimal_depth3 :
    (∀ {d : Nat} (_hd : 1 ≤ d) (α : Fin d → ℚ),
      (∀ i, |α i| ≤ 1) → |∑ i, α i| ≤ 1 →
      (nodeBiasDelta 3 α : ℝ) ≤ 65536 * (d : ℝ) ^ (1 / 4 : ℝ)) ∧
    (∀ (k : Nat) (hk : 2 ≤ k),
      (k : ℚ) / 4 ≤ nodeBiasDelta 3 (prop25Word k hk)) ∧
    (∀ (k : Nat) (hk : 2 ≤ k) (Tstar : WTree (Fin (k ^ 4))),
      Tstar.ValidOn Finset.univ → Tstar.depth ≤ 3 →
      (k : ℚ) ^ 4 / 2 - 2 * (k : ℚ) ^ 3 ≤ (Tstar.natPathBias (prop25IntWord k hk) : ℚ)) ∧
    (type_of% @PNP.LST22DyadicTightnessAndIMMLem7Core.lst22_lemma7_imm_setMultilin_lb) ∧
    (type_of% @PNP.LST22DyadicTightnessAndIMMLem7Core.lst22_lemma7_imm_constDepth_lb) ∧
    (type_of% @PNP.BDS22RelativeRankBarrierCore.bds22_theorem2_setMultilin_lb) := by
  refine ⟨fun hd α hbnd hsum => ?_,
    fun k hk => (lst22_prop25_depth3_nodebias_lb k hk).2.2.2,
    fun k hk => (lst22_prop25_intWord_spec k hk).2.2,
    @PNP.LST22DyadicTightnessAndIMMLem7Core.lst22_lemma7_imm_setMultilin_lb,
    @PNP.LST22DyadicTightnessAndIMMLem7Core.lst22_lemma7_imm_constDepth_lb,
    @PNP.BDS22RelativeRankBarrierCore.bds22_theorem2_setMultilin_lb⟩
  obtain ⟨_, _, _, _, _, h⟩ := lst22_theorem23_depth3_nodebias_ub hd α hbnd hsum
  exact h

/-! ## Section 2: Higher-Depth Saturation Barrier (`Theorem 27`, `Lemma 28`, `[P2-E-TR22-6]`) -/

/-- Growth parameter `Γ(Δ) = 2^{(log₂ Δ)^2 / 10} = exp((ln Δ)^2 / (10 · ln 2))`. -/
noncomputable def lst22Gamma (Δ : Nat) : ℝ :=
  Real.exp ((Real.log (Δ : ℝ)) ^ 2 / (10 * Real.log 2))

/-- Threshold exponent `ε(Δ) = (log₂ Δ) / Δ = ln Δ / (Δ · ln 2)`. -/
noncomputable def lst22Eps (Δ : Nat) : ℝ :=
  Real.log (Δ : ℝ) / (Real.log 2 * (Δ : ℝ))

/-- Paper's original leading constant `2 · 2^{Δ · Γ(Δ)}` (falsified by `[P2-E-TR22-6]`
for `Δ ≥ 1025`). -/
noncomputable def lst22OrigC (Δ : Nat) : ℝ :=
  2 * (2 : ℝ) ^ ((Δ : ℝ) * lst22Gamma Δ)

/-- Repaired leading constant `2 · 2^{Δ · ⌈log₂ Δ⌉ · Γ(Δ)}` passing `(12)–(14)` for all
`Δ ≥ 1025`. -/
noncomputable def lst22RepairedC (Δ : Nat) : ℝ :=
  2 * (2 : ℝ) ^ ((Δ : ℝ) * (Nat.clog 2 Δ : ℝ) * lst22Gamma Δ)

/-- Elementary `ln 2` rational enclosure from `Real.log_two_gt_d9` and `Real.log_two_lt_d9`,
including `(24 / 35) < ln 2` (equivalent to `(8 / 35) / ln 2 < 1 / 3` for `(14)`). -/
theorem lst22_log_two_rat_bounds :
    (24 / 35 : ℝ) < Real.log 2 ∧ (69 / 100 : ℝ) < Real.log 2 ∧ Real.log 2 < (70 / 100 : ℝ) := by
  refine ⟨lt_trans (by norm_num) Real.log_two_gt_d9,
    lt_trans (by norm_num) Real.log_two_gt_d9,
    lt_trans Real.log_two_lt_d9 (by norm_num)⟩

private theorem lst22_gamma_pos (Δ : Nat) : 0 < lst22Gamma Δ :=
  Real.exp_pos _

private theorem lst22_gamma_mono {a b : Nat} (ha : 1 ≤ a) (hab : a ≤ b) :
    lst22Gamma a ≤ lst22Gamma b := by
  unfold lst22Gamma
  apply Real.exp_le_exp.mpr
  refine div_le_div_of_nonneg_right ?_ (by positivity [Real.log_pos (by norm_num : (1 : ℝ) < 2)])
  have h1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hlog : 0 ≤ Real.log (a : ℝ) := Real.log_nonneg h1
  have hle : Real.log (a : ℝ) ≤ Real.log (b : ℝ) := Real.log_le_log (by linarith) (by exact_mod_cast hab)
  nlinarith

private theorem lst22_gamma_ge_one (Δ : Nat) : 1 ≤ lst22Gamma Δ := by
  unfold lst22Gamma
  exact Real.one_le_exp (div_nonneg (sq_nonneg _) (by positivity [Real.log_pos (by norm_num : (1 : ℝ) < 2)]))

private theorem lst22_gamma_le_self {Δ : Nat} (hΔ2 : 2 ≤ Δ) (hΔ1024 : Δ ≤ 1024) :
    lst22Gamma Δ ≤ (Δ : ℝ) := by
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
  have hΔ_ge1 : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast (by omega : 1 ≤ Δ)
  have hle_pow : (Δ : ℝ) ≤ (2 : ℝ) ^ 10 := by exact_mod_cast (by omega : Δ ≤ 2 ^ 10)
  have hlog_le : Real.log (Δ : ℝ) ≤ 10 * Real.log 2 := by
    calc Real.log (Δ : ℝ) ≤ Real.log ((2 : ℝ) ^ 10) := Real.log_le_log hΔ_pos hle_pow
      _ = 10 * Real.log 2 := by rw [Real.log_pow]; norm_num
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_nn : 0 ≤ Real.log (Δ : ℝ) := Real.log_nonneg hΔ_ge1
  have hdiv : (Real.log (Δ : ℝ)) ^ 2 / (10 * Real.log 2) ≤ Real.log (Δ : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  calc lst22Gamma Δ = Real.exp ((Real.log (Δ : ℝ)) ^ 2 / (10 * Real.log 2)) := rfl
    _ ≤ Real.exp (Real.log (Δ : ℝ)) := Real.exp_le_exp.mpr hdiv
    _ = (Δ : ℝ) := Real.exp_log hΔ_pos

/-- Elementary convexity/exponential inequality `(12)`: for all `0 ≤ x ≤ 1 / 2`,
`1 - (1 / 2) ^ x ≥ x / 2` (equivalently `(1 / 2) ^ x ≤ 1 - x / 2`). -/
theorem lst22_one_sub_neg_rpow_half_ge {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    (1 / 2 : ℝ) ^ x ≤ 1 - x / 2 := by
  have hln2_lo : (69 / 100 : ℝ) < Real.log 2 := lst22_log_two_rat_bounds.2.1
  have hln2_pos : 0 < Real.log 2 := by linarith
  have hexp : 1 + x * Real.log 2 ≤ Real.exp (x * Real.log 2) := by
    linarith [Real.add_one_le_exp (x * Real.log 2)]
  have hprod : 1 ≤ (1 - x / 2) * (1 + x * Real.log 2) := by
    have hcoeff : 0 ≤ Real.log 2 - 1 / 2 - x * Real.log 2 / 2 := by nlinarith
    nlinarith
  have h1p : 0 < 1 + x * Real.log 2 := by positivity
  have hrec : (Real.exp (x * Real.log 2))⁻¹ ≤ (1 + x * Real.log 2)⁻¹ :=
    inv_anti₀ h1p hexp
  have hinv_le : (1 + x * Real.log 2)⁻¹ ≤ 1 - x / 2 :=
    (inv_le_iff_one_le_mul₀' h1p).mpr (by linarith)
  have hrpow : (1 / 2 : ℝ) ^ x = (Real.exp (x * Real.log 2))⁻¹ := by
    rw [one_div, Real.inv_rpow (by positivity), Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 2),
      mul_comm (Real.log 2) x]
  rw [hrpow]
  exact hrec.trans hinv_le

/-- **`[P2-E-TR22-6]` Falsification (`lst22_orig_C_delta_fails_13_14`):**
At `Δ = 1025` (`m = 512`), the paper's original constant `origC 1025 = 2 · 2^{1025 · Γ(1025)}`
gives `log₂ d ≤ 2 + 1025 · Γ(1025)` (even for `d = ⌈origC 1025⌉`), which is strictly smaller
than **both** `(2 / ε(1025)) · Γ(1024) · log₂(4 Γ(1025))` (the RHS of `(13)`) and
`(4 / ε(1025)) · Γ(512) · log₂(4 Γ(1025))` (the RHS of `(14)`). -/
theorem lst22_orig_C_delta_fails_13_14 :
    (∀ d : Nat, 1 ≤ d → (d : ℝ) ≤ lst22OrigC 1025 + 1 →
      Real.log (d : ℝ) / Real.log 2 ≤ 2 + 1025 * lst22Gamma 1025) ∧
    2 + 1025 * lst22Gamma 1025 <
      (2 / lst22Eps 1025) * lst22Gamma 1024 * (Real.log (4 * lst22Gamma 1025) / Real.log 2) ∧
    2 + 1025 * lst22Gamma 1025 <
      (4 / lst22Eps 1025) * lst22Gamma 512 * (Real.log (4 * lst22Gamma 1025) / Real.log 2) := by
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have horig_ge2 : 2 ≤ lst22OrigC 1025 := by
    unfold lst22OrigC
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((1025 : ℝ) * lst22Gamma 1025) :=
      Real.one_le_rpow (by norm_num) (by positivity [lst22_gamma_pos 1025])
    push_cast; linarith
  have hd_le : ∀ d : Nat, 1 ≤ d → (d : ℝ) ≤ lst22OrigC 1025 + 1 →
      Real.log (d : ℝ) / Real.log 2 ≤ 2 + 1025 * lst22Gamma 1025 := by
    intro d hd1 hd_le
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have hd_2 : (d : ℝ) ≤ 2 * lst22OrigC 1025 := by linarith
    have hlog2_4 : Real.log (2 * lst22OrigC 1025) =
        2 * Real.log 2 + (1025 : ℝ) * lst22Gamma 1025 * Real.log 2 := by
      unfold lst22OrigC
      have heq2 : 2 * (2 * (2 : ℝ) ^ (((1025 : Nat) : ℝ) * lst22Gamma 1025)) =
          (2 : ℝ) ^ 2 * (2 : ℝ) ^ ((1025 : ℝ) * lst22Gamma 1025) := by norm_num; ring
      rw [heq2, Real.log_mul (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _).ne',
        Real.log_pow, Real.log_rpow (by norm_num)]
      push_cast; ring
    have hle_r : Real.log (d : ℝ) ≤ Real.log (2 * lst22OrigC 1025) :=
      Real.log_le_log hd_pos hd_2
    rw [div_le_iff₀ hln2_pos]
    calc Real.log (d : ℝ) ≤ 2 * Real.log 2 + (1025 : ℝ) * lst22Gamma 1025 * Real.log 2 :=
          hle_r.trans_eq hlog2_4
      _ = (2 + 1025 * lst22Gamma 1025) * Real.log 2 := by ring
  have hpow1025 : (1025 : ℝ) ^ 10 < (2 : ℝ) ^ 101 := by norm_num
  have hlog1025 : Real.log 1025 < (101 / 10 : ℝ) * Real.log 2 := by
    have h1 : Real.log ((1025 : ℝ) ^ 10) < Real.log ((2 : ℝ) ^ 101) :=
      Real.log_lt_log (by positivity) hpow1025
    rw [Real.log_pow, Real.log_pow] at h1
    push_cast at h1; linarith
  have heps_lt : lst22Eps 1025 < 101 / 10250 := by
    unfold lst22Eps
    rw [Nat.cast_ofNat, div_lt_iff₀ (by positivity)]
    linarith
  have heps_pos : 0 < lst22Eps 1025 := by
    unfold lst22Eps
    exact div_pos (Real.log_pos (by norm_num)) (by positivity)
  have hgam512_gt : (274 : ℝ) < lst22Gamma 512 := by
    have h512 : Real.log 512 = 9 * Real.log 2 := by
      rw [show (512 : ℝ) = (2 : ℝ) ^ 9 by norm_num, Real.log_pow]; norm_num
    have hexp_eq : lst22Gamma 512 = (2 : ℝ) ^ (81 / 10 : ℝ) := by
      unfold lst22Gamma
      rw [Nat.cast_ofNat, h512, Real.rpow_def_of_pos (by norm_num)]
      congr 1; field_simp; ring
    have h274_pow : (274 : ℝ) ^ 10 < (2 : ℝ) ^ 81 := by norm_num
    have h274_r : (274 : ℝ) ^ 10 < ((2 : ℝ) ^ (81 / 10 : ℝ)) ^ 10 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (81 / 10 : ℝ)) 10, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hexp_eq]
    exact lt_of_pow_lt_pow_left₀ 10 (Real.rpow_nonneg (by norm_num) _) h274_r
  have hgam1025_lt : lst22Gamma 1025 < 1219 := by
    have hsq_div : (Real.log 1025) ^ 2 / (10 * Real.log 2) ≤ (41 / 4 : ℝ) * Real.log 2 := by
      rw [div_le_iff₀ (by positivity)]
      have h0 : 0 ≤ Real.log 1025 := Real.log_nonneg (by norm_num)
      nlinarith
    have hexp_le : lst22Gamma 1025 ≤ 1024 * (2 : ℝ) ^ (1 / 4 : ℝ) := by
      unfold lst22Gamma
      calc Real.exp ((Real.log (1025 : Nat)) ^ 2 / (10 * Real.log 2))
          ≤ Real.exp ((41 / 4 : ℝ) * Real.log 2) := by exact Real.exp_le_exp.mpr (by simpa using hsq_div)
        _ = (2 : ℝ) ^ (41 / 4 : ℝ) := by
            rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
        _ = (2 : ℝ) ^ (10 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_add (by norm_num)]; norm_num
        _ = 1024 * (2 : ℝ) ^ (1 / 4 : ℝ) := by norm_num
    have h2q : (2 : ℝ) ^ (1 / 4 : ℝ) < 119 / 100 := by
      have hpow4 : ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 < (119 / 100 : ℝ) ^ 4 := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul (by norm_num)]
        norm_num
      exact lt_of_pow_lt_pow_left₀ 4 (by positivity) hpow4
    linarith
  have hgam1024_eq : lst22Gamma 1024 = 1024 := by
    unfold lst22Gamma
    have h1024 : Real.log ((1024 : Nat) : ℝ) = 10 * Real.log 2 := by
      rw [show ((1024 : Nat) : ℝ) = (2 : ℝ) ^ 10 by norm_num, Real.log_pow]; norm_num
    rw [h1024]
    have hsimp : (10 * Real.log 2) ^ 2 / (10 * Real.log 2) = 10 * Real.log 2 := by
      field_simp [hln2_pos.ne']
    rw [hsimp, show (10 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ 10) by rw [Real.log_pow]; norm_num,
      Real.exp_log (by positivity)]
    norm_num
  have hgam1025_gt1024 : 1024 < lst22Gamma 1025 := by
    unfold lst22Gamma
    have hlt_exp : (Real.log (1024 : ℝ)) ^ 2 / (10 * Real.log 2) <
        (Real.log (1025 : ℝ)) ^ 2 / (10 * Real.log 2) := by
      refine div_lt_div_of_pos_right ?_ (by positivity)
      have hl : Real.log 1024 < Real.log 1025 := Real.log_lt_log (by norm_num) (by norm_num)
      have h0 : 0 < Real.log 1024 := Real.log_pos (by norm_num)
      nlinarith
    have h1024_r : Real.exp ((Real.log (1024 : ℝ)) ^ 2 / (10 * Real.log 2)) = 1024 := by
      simpa [lst22Gamma] using hgam1024_eq
    rw [← h1024_r]
    exact Real.exp_lt_exp.mpr (by simpa using hlt_exp)
  have hlog_4gam : 12 < Real.log (4 * lst22Gamma 1025) / Real.log 2 := by
    rw [lt_div_iff₀ hln2_pos]
    have h4g : (2 : ℝ) ^ 12 < 4 * lst22Gamma 1025 := by linarith
    have h1 := Real.log_lt_log (by positivity) h4g
    rw [Real.log_pow] at h1
    push_cast at h1; exact h1
  have hinv_eps : (10250 / 101 : ℝ) < 1 / lst22Eps 1025 := by
    rw [lt_div_iff₀ heps_pos]; linarith
  have hrhs14 : (2 + 1025 * lst22Gamma 1025) <
      (4 / lst22Eps 1025) * lst22Gamma 512 * (Real.log (4 * lst22Gamma 1025) / Real.log 2) := by
    have h4inv : 4 * (10250 / 101 : ℝ) < 4 / lst22Eps 1025 := by
      rw [div_eq_mul_inv (4 : ℝ) (lst22Eps 1025)]
      exact mul_lt_mul_of_pos_left (by simpa [one_div] using hinv_eps) (by norm_num)
    have hm1 : 4 * (10250 / 101 : ℝ) * 274 * 12 <
        (4 / lst22Eps 1025) * lst22Gamma 512 * (Real.log (4 * lst22Gamma 1025) / Real.log 2) := by
      have hb : 0 < 4 / lst22Eps 1025 := div_pos (by norm_num) heps_pos
      have hc : (4 * (10250 / 101 : ℝ)) * 274 < (4 / lst22Eps 1025) * lst22Gamma 512 :=
        mul_lt_mul' h4inv.le hgam512_gt (by positivity) hb
      exact mul_lt_mul' hc.le hlog_4gam (by positivity) (by positivity)
    linarith
  have hrhs13 : (2 + 1025 * lst22Gamma 1025) <
      (2 / lst22Eps 1025) * lst22Gamma 1024 * (Real.log (4 * lst22Gamma 1025) / Real.log 2) := by
    have h2inv : 2 * (10250 / 101 : ℝ) < 2 / lst22Eps 1025 := by
      rw [div_eq_mul_inv (2 : ℝ) (lst22Eps 1025)]
      exact mul_lt_mul_of_pos_left (by simpa [one_div] using hinv_eps) (by norm_num)
    have hm1 : 2 * (10250 / 101 : ℝ) * 1024 * 12 <
        (2 / lst22Eps 1025) * lst22Gamma 1024 * (Real.log (4 * lst22Gamma 1025) / Real.log 2) := by
      have hb : 0 < 2 / lst22Eps 1025 := div_pos (by norm_num) heps_pos
      have hc : (2 * (10250 / 101 : ℝ)) * 1024 < (2 / lst22Eps 1025) * lst22Gamma 1024 := by
        rw [hgam1024_eq]; exact mul_lt_mul_of_pos_right h2inv (by positivity)
      exact mul_lt_mul' hc.le hlog_4gam (by positivity) (by positivity)
    linarith
  exact ⟨hd_le, hrhs13, hrhs14⟩

/-- Elementary `(13)` ratio lower bound without calculus: for `Δ ≥ 1025`,
`1 - ε(Δ) / 2 ≤ Γ(Δ - 1) / Γ(Δ)` via `Real.log_le_sub_one_of_pos` and `Real.add_one_le_exp`. -/
theorem lst22_gamma_step_ratio_ge {Δ : Nat} (hΔ : 1025 ≤ Δ) :
    1 - lst22Eps Δ / 2 ≤ lst22Gamma (Δ - 1) / lst22Gamma Δ := by
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
  have hΔ1_pos : (0 : ℝ) < ((Δ - 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < Δ - 1)
  have hdiv_pos : 0 < (Δ : ℝ) / ((Δ - 1 : Nat) : ℝ) := div_pos hΔ_pos hΔ1_pos
  have hlog_sub : Real.log (Δ : ℝ) - Real.log ((Δ - 1 : Nat) : ℝ) ≤ 1 / ((Δ - 1 : Nat) : ℝ) := by
    rw [← Real.log_div hΔ_pos.ne' hΔ1_pos.ne']
    have h1 := Real.log_le_sub_one_of_pos hdiv_pos
    have hne : (Δ : ℝ) - 1 ≠ 0 := by
      have : (1025 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
      linarith
    have heq : (Δ : ℝ) / ((Δ - 1 : Nat) : ℝ) - 1 = 1 / ((Δ - 1 : Nat) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ Δ), Nat.cast_one]
      field_simp [hne]; ring
    linarith
  have hlog_sum : Real.log (Δ : ℝ) + Real.log ((Δ - 1 : Nat) : ℝ) ≤ 2 * Real.log (Δ : ℝ) := by
    have hΔ_le : ((Δ - 1 : Nat) : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast (by omega : Δ - 1 ≤ Δ)
    have hle := Real.log_le_log hΔ1_pos hΔ_le
    linarith
  have hlog_nn : 0 ≤ Real.log (Δ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Δ))
  have hsq_diff : (Real.log (Δ : ℝ)) ^ 2 - (Real.log ((Δ - 1 : Nat) : ℝ)) ^ 2 ≤
      2 * Real.log (Δ : ℝ) / ((Δ - 1 : Nat) : ℝ) := by
    have hfact : (Real.log (Δ : ℝ)) ^ 2 - (Real.log ((Δ - 1 : Nat) : ℝ)) ^ 2 =
        (Real.log (Δ : ℝ) + Real.log ((Δ - 1 : Nat) : ℝ)) *
          (Real.log (Δ : ℝ) - Real.log ((Δ - 1 : Nat) : ℝ)) := by ring
    rw [hfact]
    have hsub_nn : 0 ≤ Real.log (Δ : ℝ) - Real.log ((Δ - 1 : Nat) : ℝ) := by
      have hΔ_le : ((Δ - 1 : Nat) : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast (by omega : Δ - 1 ≤ Δ)
      have := Real.log_le_log hΔ1_pos hΔ_le
      linarith
    calc (Real.log (Δ : ℝ) + Real.log ((Δ - 1 : Nat) : ℝ)) *
          (Real.log (Δ : ℝ) - Real.log ((Δ - 1 : Nat) : ℝ))
        ≤ (2 * Real.log (Δ : ℝ)) * (1 / ((Δ - 1 : Nat) : ℝ)) :=
          mul_le_mul hlog_sum hlog_sub hsub_nn (by positivity)
      _ = 2 * Real.log (Δ : ℝ) / ((Δ - 1 : Nat) : ℝ) := by ring
  have h5_le : 2 * (Δ : ℝ) ≤ 5 * ((Δ - 1 : Nat) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ Δ), Nat.cast_one]
    have : (1025 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
    linarith
  have hexp_diff : ((Real.log (Δ : ℝ)) ^ 2 - (Real.log ((Δ - 1 : Nat) : ℝ)) ^ 2) / (10 * Real.log 2) ≤
      lst22Eps Δ / 2 := by
    unfold lst22Eps
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : ((Real.log (Δ : ℝ)) ^ 2 - (Real.log ((Δ - 1 : Nat) : ℝ)) ^ 2) * (Real.log 2 * (Δ : ℝ) * 2) ≤
        (2 * Real.log (Δ : ℝ) / ((Δ - 1 : Nat) : ℝ)) * (Real.log 2 * (Δ : ℝ) * 2) :=
      mul_le_mul_of_nonneg_right hsq_diff (by positivity)
    have h2 : (2 * Real.log (Δ : ℝ) / ((Δ - 1 : Nat) : ℝ)) * (Real.log 2 * (Δ : ℝ) * 2) ≤
        Real.log (Δ : ℝ) * (10 * Real.log 2) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hΔ1_pos]
      nlinarith [mul_nonneg hlog_nn hln2_pos.le]
    exact h1.trans h2
  have hratio : lst22Gamma (Δ - 1) / lst22Gamma Δ =
      Real.exp (-(((Real.log (Δ : ℝ)) ^ 2 - (Real.log ((Δ - 1 : Nat) : ℝ)) ^ 2) / (10 * Real.log 2))) := by
    unfold lst22Gamma
    rw [← Real.exp_sub]
    congr 1; ring
  rw [hratio]
  have h1 := Real.add_one_le_exp (-lst22Eps Δ / 2)
  have h2 : Real.exp (-lst22Eps Δ / 2) ≤
      Real.exp (-(((Real.log (Δ : ℝ)) ^ 2 - (Real.log ((Δ - 1 : Nat) : ℝ)) ^ 2) / (10 * Real.log 2))) :=
    Real.exp_le_exp.mpr (by linarith)
  linarith

/-- Elementary `(14)` ratio lower bound without calculus: for `Δ ≥ 1025` and `m = (Δ - 1) / 2`,
`(5 / 4) · ε(Δ) ≤ Γ(m) / Γ(Δ)` via `Real.log_le_sub_one_of_pos` and `(24 / 35) < ln 2`. -/
theorem lst22_gamma_half_ratio_ge {Δ : Nat} (hΔ : 1025 ≤ Δ) :
    (5 / 4 : ℝ) * lst22Eps Δ ≤ lst22Gamma ((Δ - 1) / 2) / lst22Gamma Δ := by
  set m := (Δ - 1) / 2
  have hm_ge : 512 ≤ m := by dsimp only [m]; omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h7_15 : (7 : ℝ) * (Δ : ℝ) ≤ 15 * (m : ℝ) := by exact_mod_cast (by omega : 7 * Δ ≤ 15 * m)
  have hdiv_le : (Δ : ℝ) / (m : ℝ) ≤ 15 / 7 := by
    rw [div_le_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 7)]; linarith
  have hlog_diff : Real.log (Δ : ℝ) - Real.log (m : ℝ) ≤ 8 / 7 := by
    rw [← Real.log_div hΔ_pos.ne' hm_pos.ne']
    exact (Real.log_le_sub_one_of_pos (div_pos hΔ_pos hm_pos)).trans (by linarith)
  have hlog_sum : Real.log (Δ : ℝ) + Real.log (m : ℝ) ≤ 2 * Real.log (Δ : ℝ) := by
    have hm_le : (m : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast (by omega : m ≤ Δ)
    have hle := Real.log_le_log hm_pos hm_le
    linarith
  have hlog_nn : 0 ≤ Real.log (Δ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Δ))
  have hsub_nn : 0 ≤ Real.log (Δ : ℝ) - Real.log (m : ℝ) := by
    have hm_le : (m : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast (by omega : m ≤ Δ)
    have := Real.log_le_log hm_pos hm_le
    linarith
  have h835 : (8 / 35 : ℝ) / Real.log 2 < 1 / 3 := by
    rw [div_lt_div_iff₀ hln2_pos (by norm_num : (0 : ℝ) < 3)]
    have h24 : (24 / 35 : ℝ) < Real.log 2 := lst22_log_two_rat_bounds.1
    linarith
  have hsq_bound : ((Real.log (Δ : ℝ)) ^ 2 - (Real.log (m : ℝ)) ^ 2) / (10 * Real.log 2) ≤
      (1 / 3 : ℝ) * Real.log (Δ : ℝ) := by
    have hfact : (Real.log (Δ : ℝ)) ^ 2 - (Real.log (m : ℝ)) ^ 2 =
        (Real.log (Δ : ℝ) + Real.log (m : ℝ)) * (Real.log (Δ : ℝ) - Real.log (m : ℝ)) := by ring
    rw [hfact]
    calc (Real.log (Δ : ℝ) + Real.log (m : ℝ)) * (Real.log (Δ : ℝ) - Real.log (m : ℝ)) / (10 * Real.log 2)
        ≤ (2 * Real.log (Δ : ℝ)) * (8 / 7 : ℝ) / (10 * Real.log 2) :=
          div_le_div_of_nonneg_right (mul_le_mul hlog_sum hlog_diff hsub_nn (by positivity)) (by positivity)
      _ = ((8 / 35 : ℝ) / Real.log 2) * Real.log (Δ : ℝ) := by ring
      _ ≤ (1 / 3 : ℝ) * Real.log (Δ : ℝ) := mul_le_mul_of_nonneg_right h835.le hlog_nn
  have hratio : lst22Gamma m / lst22Gamma Δ =
      Real.exp (-(((Real.log (Δ : ℝ)) ^ 2 - (Real.log (m : ℝ)) ^ 2) / (10 * Real.log 2))) := by
    unfold lst22Gamma
    rw [← Real.exp_sub]; congr 1; ring
  have hgam_ge_rpow : (Δ : ℝ) ^ (-(1 / 3 : ℝ)) ≤ lst22Gamma m / lst22Gamma Δ := by
    rw [hratio, Real.rpow_def_of_pos hΔ_pos]
    exact Real.exp_le_exp.mpr (by linarith)
  set u : ℝ := (Δ : ℝ) ^ (1 / 6 : ℝ)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hΔ_pos _
  have hu3 : 3 < u := by
    have h729 : (3 : ℝ) ^ 6 < (Δ : ℝ) := by exact_mod_cast (by omega : 3 ^ 6 < Δ)
    have h6 : u ^ 6 = (Δ : ℝ) := by
      dsimp only [u]; rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul hΔ_pos.le]; norm_num
    rw [← h6] at h729
    exact lt_of_pow_lt_pow_left₀ 6 hu_pos.le h729
  have hu_6 : u ^ 6 = (Δ : ℝ) := by
    dsimp only [u]; rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul hΔ_pos.le]; norm_num
  have hlog_u : Real.log (Δ : ℝ) = 6 * Real.log u := by
    rw [← hu_6, Real.log_pow]; norm_num
  have hlog_lt_u : Real.log u < u := (Real.log_le_sub_one_of_pos hu_pos).trans_lt (by linarith)
  have hln2_69 : (69 / 100 : ℝ) < Real.log 2 := lst22_log_two_rat_bounds.2.1
  have hu4 : 27 * u < u ^ 4 := by
    have hu2 : 9 < u ^ 2 := by nlinarith
    have hu3' : 27 < u ^ 3 := by nlinarith
    nlinarith
  have hlog_mul_lt : (5 / 4 : ℝ) * Real.log (Δ : ℝ) ≤ Real.log 2 * u ^ 4 := by
    have h1 : (5 / 4 : ℝ) * Real.log (Δ : ℝ) < (15 / 2 : ℝ) * u := by linarith
    have h2 : (15 / 2 : ℝ) * u < (69 / 100 : ℝ) * (27 * u) := by linarith
    have h3 : (69 / 100 : ℝ) * (27 * u) < Real.log 2 * u ^ 4 := by nlinarith
    linarith
  have hrpow_u : (Δ : ℝ) ^ (-(1 / 3 : ℝ)) = u ^ (-2 : ℤ) := by
    rw [← hu_6, ← Real.rpow_natCast u 6, ← Real.rpow_mul hu_pos.le]
    norm_num [Real.rpow_intCast]
  have heps_le : (5 / 4 : ℝ) * lst22Eps Δ ≤ (Δ : ℝ) ^ (-(1 / 3 : ℝ)) := by
    unfold lst22Eps
    have hu_neg2 : u ^ (-2 : ℤ) = 1 / u ^ 2 := by
      rw [zpow_neg, show (u ^ (2 : ℤ) : ℝ) = u ^ 2 by norm_cast, one_div]
    rw [hrpow_u, hu_neg2]
    nth_rw 2 [← hu_6]
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    calc (5 / 4 : ℝ) * Real.log (Δ : ℝ) * u ^ 2
        ≤ (Real.log 2 * u ^ 4) * u ^ 2 := mul_le_mul_of_nonneg_right hlog_mul_lt (by positivity)
      _ = 1 * (Real.log 2 * u ^ 6) := by ring
  exact heps_le.trans hgam_ge_rpow

private theorem lst22_eps_lt_half {Δ : Nat} (hΔ : 1025 ≤ Δ) : lst22Eps Δ < 1 / 2 := by
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set r : ℝ := (Δ : ℝ) ^ (1 / 4 : ℝ)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hΔ_pos _
  have hr4 : r ^ 4 = (Δ : ℝ) := by
    dsimp only [r]; rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hΔ_pos.le]; norm_num
  have hr5 : 5 < r := by
    have h625 : (5 : ℝ) ^ 4 < (Δ : ℝ) := by exact_mod_cast (by omega : 5 ^ 4 < Δ)
    rw [← hr4] at h625
    exact lt_of_pow_lt_pow_left₀ 4 hr_pos.le h625
  have hr2 : 25 < r ^ 2 := by nlinarith
  have hr3 : 125 < r ^ 3 := by nlinarith
  have hlog_r : Real.log r < r := (Real.log_le_sub_one_of_pos hr_pos).trans_lt (by linarith)
  have hlog_Δ : Real.log (Δ : ℝ) = 4 * Real.log r := by
    rw [← hr4, Real.log_pow]; norm_num
  have hln2_69 : (69 / 100 : ℝ) < Real.log 2 := lst22_log_two_rat_bounds.2.1
  have hmul_125 : (8 : ℝ) * r < (69 / 100 : ℝ) * (125 * r) := by linarith
  have hmul_r4 : (69 / 100 : ℝ) * (125 * r) < Real.log 2 * r ^ 4 := by
    calc (69 / 100 : ℝ) * (125 * r)
        < Real.log 2 * (125 * r) := mul_lt_mul_of_pos_right hln2_69 (by positivity)
      _ < Real.log 2 * (r ^ 3 * r) := by
          apply mul_lt_mul_of_pos_left _ hln2_pos
          exact mul_lt_mul_of_pos_right hr3 hr_pos
      _ = Real.log 2 * r ^ 4 := by ring
  have h2log_lt : 2 * Real.log (Δ : ℝ) < Real.log 2 * (Δ : ℝ) := by
    rw [hlog_Δ, ← hr4]; linarith
  unfold lst22Eps
  rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
  linarith

private theorem lst22_repairedC_ge_eight {Δ : Nat} (hΔ : 2 ≤ Δ) : 8 ≤ lst22RepairedC Δ := by
  unfold lst22RepairedC
  have hclog1 : 1 ≤ Nat.clog 2 Δ := by
    by_contra h0
    have h0c : Nat.clog 2 Δ = 0 := by omega
    have hpow := Nat.le_pow_clog (by omega : 1 < 2) Δ
    rw [h0c] at hpow
    omega
  have hpow : (2 : ℝ) ^ (2 : ℝ) ≤ (2 : ℝ) ^ ((Δ : ℝ) * (Nat.clog 2 Δ : ℝ) * lst22Gamma Δ) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hΔr : (2 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
    have hcr : (1 : ℝ) ≤ (Nat.clog 2 Δ : ℝ) := by exact_mod_cast hclog1
    have hgr : 1 ≤ lst22Gamma Δ := lst22_gamma_ge_one Δ
    have hΔc : 2 ≤ (Δ : ℝ) * (Nat.clog 2 Δ : ℝ) := by nlinarith
    nlinarith
  nlinarith [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]

private theorem lst22_repairedC_ge_400 {Δ : Nat} (hΔ : 1025 ≤ Δ) : 400 ≤ lst22RepairedC Δ := by
  unfold lst22RepairedC
  have hc11 : 11 ≤ Nat.clog 2 Δ := by
    by_contra hlt
    have hle10 : Nat.clog 2 Δ ≤ 10 := by omega
    have hpow := Nat.le_pow_clog (by omega : 1 < 2) Δ
    have hle : 2 ^ Nat.clog 2 Δ ≤ 2 ^ 10 := Nat.pow_le_pow_right (by omega) hle10
    omega
  have hpow : (2 : ℝ) ^ (8 : ℝ) ≤ (2 : ℝ) ^ ((Δ : ℝ) * (Nat.clog 2 Δ : ℝ) * lst22Gamma Δ) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hΔr : (1025 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
    have hcr : (11 : ℝ) ≤ (Nat.clog 2 Δ : ℝ) := by exact_mod_cast hc11
    have hgr : 1 ≤ lst22Gamma Δ := lst22_gamma_ge_one Δ
    have hΔc : 11275 ≤ (Δ : ℝ) * (Nat.clog 2 Δ : ℝ) := by nlinarith
    nlinarith
  nlinarith [show (2 : ℝ) ^ (8 : ℝ) = 256 by norm_num]

private theorem lst22_repairedC_hCm {Δ : Nat} (hΔ : 1025 ≤ Δ) :
    lst22RepairedC ((Δ - 1) / 2) * (15 : ℝ) ^ (1 / lst22Gamma ((Δ - 1) / 2)) ≤ lst22RepairedC Δ / 8 := by
  set Γ := lst22Gamma Δ
  set m := (Δ - 1) / 2
  have hm_ge512 : 512 ≤ m := by dsimp only [m]; omega
  have hclog_ge : 11 ≤ Nat.clog 2 Δ := by
    by_contra hlt
    have hle10 : Nat.clog 2 Δ ≤ 10 := by omega
    have hpow := Nat.le_pow_clog (by omega : 1 < 2) Δ
    have hle : 2 ^ Nat.clog 2 Δ ≤ 2 ^ 10 := Nat.pow_le_pow_right (by omega) hle10
    omega
  have hgam_ge100 : 100 < Γ := by
    have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1024 : (2 : ℝ) ^ 10 ≤ (Δ : ℝ) := by exact_mod_cast (by omega : 1024 ≤ Δ)
    have hlog_ge : 10 * Real.log 2 ≤ Real.log (Δ : ℝ) := by
      calc 10 * Real.log 2 = Real.log ((2 : ℝ) ^ 10) := by rw [Real.log_pow]; norm_num
        _ ≤ Real.log (Δ : ℝ) := Real.log_le_log (by positivity) h1024
    have h10_exp : 10 * Real.log 2 ≤ (Real.log (Δ : ℝ)) ^ 2 / (10 * Real.log 2) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith only [hlog_ge, hln2_pos]
    have h2_10 : (1024 : ℝ) = Real.exp (10 * Real.log 2) := by
      rw [show (10 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ 10) by rw [Real.log_pow]; norm_num,
        Real.exp_log (by positivity)]
      norm_num
    have hexp := Real.exp_le_exp.mpr h10_exp
    rw [← h2_10] at hexp
    change (1024 : ℝ) ≤ Γ at hexp
    linarith
  have hgam_m_ge : 274 < lst22Gamma m := by
    have h512 : Real.log 512 = 9 * Real.log 2 := by
      rw [show (512 : ℝ) = (2 : ℝ) ^ 9 by norm_num, Real.log_pow]; norm_num
    have hexp_eq : lst22Gamma 512 = (2 : ℝ) ^ (81 / 10 : ℝ) := by
      unfold lst22Gamma
      rw [Nat.cast_ofNat, h512, Real.rpow_def_of_pos (by norm_num)]
      congr 1; field_simp; ring
    have h274_pow : (274 : ℝ) ^ 10 < (2 : ℝ) ^ 81 := by norm_num
    have h274_r : (274 : ℝ) ^ 10 < ((2 : ℝ) ^ (81 / 10 : ℝ)) ^ 10 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (81 / 10 : ℝ)) 10, ← Real.rpow_mul (by norm_num)]
      norm_num
    have h512_gt : 274 < lst22Gamma 512 := by
      rw [hexp_eq]; exact lt_of_pow_lt_pow_left₀ 10 (Real.rpow_nonneg (by norm_num) _) h274_r
    exact h512_gt.trans_le (lst22_gamma_mono (by omega) hm_ge512)
  have h15 : (15 : ℝ) ^ (1 / lst22Gamma m) ≤ 2 := by
    have h15_16 : (15 : ℝ) ≤ (2 : ℝ) ^ 4 := by norm_num
    have hgam_m_pos : 0 < lst22Gamma m := lst22_gamma_pos m
    have h1 : (15 : ℝ) ^ (1 / lst22Gamma m) ≤ ((2 : ℝ) ^ 4) ^ (1 / lst22Gamma m) :=
      Real.rpow_le_rpow (by norm_num) h15_16 (div_nonneg zero_le_one hgam_m_pos.le)
    have h2 : ((2 : ℝ) ^ 4) ^ (1 / lst22Gamma m) ≤ 2 := by
      rw [← Real.rpow_natCast 2 4, ← Real.rpow_mul (by norm_num)]
      calc (2 : ℝ) ^ ((4 : ℝ) * (1 / lst22Gamma m))
          ≤ (2 : ℝ) ^ (1 : ℝ) := by
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            rw [mul_one_div, div_le_one hgam_m_pos]
            linarith [hgam_m_ge]
        _ = 2 := Real.rpow_one 2
    exact h1.trans h2
  have hclog_m : Nat.clog 2 m ≤ Nat.clog 2 Δ := Nat.clog_mono_right 2 (by dsimp only [m]; omega)
  have hgam_m_le : lst22Gamma m ≤ Γ := lst22_gamma_mono (by omega) (by dsimp only [m]; omega)
  have hexp_le : (m : ℝ) * (Nat.clog 2 m : ℝ) * lst22Gamma m + 4 ≤
      (Δ : ℝ) * (Nat.clog 2 Δ : ℝ) * Γ := by
    have hm_le : (m : ℝ) ≤ (Δ : ℝ) - 1 := by
      rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ Δ)]
      exact_mod_cast (by dsimp only [m]; omega : m ≤ Δ - 1)
    have hcl_r : (Nat.clog 2 m : ℝ) ≤ (Nat.clog 2 Δ : ℝ) := by exact_mod_cast hclog_m
    have hcl_ge11 : (11 : ℝ) ≤ (Nat.clog 2 Δ : ℝ) := by exact_mod_cast hclog_ge
    have hΔ1_r' : 0 ≤ ((Δ : ℝ) - 1) := by
      linarith [show (1025 : ℝ) ≤ (Δ : ℝ) from by exact_mod_cast hΔ]
    have hm12 : (m : ℝ) * (Nat.clog 2 m : ℝ) ≤ ((Δ : ℝ) - 1) * (Nat.clog 2 Δ : ℝ) :=
      mul_le_mul hm_le hcl_r (Nat.cast_nonneg _) hΔ1_r'
    have hm123 : (m : ℝ) * (Nat.clog 2 m : ℝ) * lst22Gamma m ≤
        ((Δ : ℝ) - 1) * (Nat.clog 2 Δ : ℝ) * Γ :=
      mul_le_mul hm12 hgam_m_le (lst22_gamma_pos _).le (mul_nonneg hΔ1_r' (Nat.cast_nonneg _))
    have hsub_add : ((Δ : ℝ) - 1) * (Nat.clog 2 Δ : ℝ) * Γ + 4 ≤
        (Δ : ℝ) * (Nat.clog 2 Δ : ℝ) * Γ := by
      have h11g : 11 ≤ (Nat.clog 2 Δ : ℝ) * Γ := by nlinarith only [hcl_ge11, hgam_ge100]
      linarith
    linarith
  have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp_le
  rw [Real.rpow_add (by norm_num), show (2 : ℝ) ^ (4 : ℝ) = 16 by norm_num] at hpow
  unfold lst22RepairedC
  calc 2 * (2 : ℝ) ^ ((m : ℝ) * (Nat.clog 2 m : ℝ) * lst22Gamma m) * (15 : ℝ) ^ (1 / lst22Gamma m)
      ≤ 2 * (2 : ℝ) ^ ((m : ℝ) * (Nat.clog 2 m : ℝ) * lst22Gamma m) * 2 :=
        mul_le_mul_of_nonneg_left h15 (by positivity)
    _ = 1 / 4 * ((2 : ℝ) ^ ((m : ℝ) * (Nat.clog 2 m : ℝ) * lst22Gamma m) * 16) := by ring
    _ ≤ 1 / 4 * (2 : ℝ) ^ ((Δ : ℝ) * (Nat.clog 2 Δ : ℝ) * Γ) :=
        mul_le_mul_of_nonneg_left hpow (by norm_num)
    _ = 2 * (2 : ℝ) ^ ((Δ : ℝ) * (Nat.clog 2 Δ : ℝ) * Γ) / 8 := by ring

/-- Verification that `lst22RepairedC Δ` passes `(12)–(14)` (`16 ≤ d^ε`, `20 ≤ d^{1-ε}`) AND
preserves inductive multiplicative factors `C_{Δ - 1} · 2^{1 / Γ(Δ - 1)} ≤ C_Δ / 8` and
`C_m · 15^{1 / Γ(m)} ≤ C_Δ / 8` for all `Δ ≥ 1025`. -/
theorem lst22_repaired_C_delta_passes_12_13_14 {Δ : Nat} (hΔ : 1025 ≤ Δ) {d : Nat}
    (hd : lst22RepairedC Δ < (d : ℝ)) :
    let Γ := lst22Gamma Δ
    let m := (Δ - 1) / 2
    let ε := lst22Eps Δ
    16 ≤ (d : ℝ) ^ ε ∧ 20 ≤ (d : ℝ) ^ (1 - ε) ∧
      ((d / 2 : Nat) : ℝ) ^ (1 / Γ) ≤ (d : ℝ) ^ (1 / Γ) * (1 - 1 / (2 * Γ)) ∧
      ((d : ℝ) ^ ((1 - ε) / lst22Gamma (Δ - 1)) ≤ (d : ℝ) ^ (1 / Γ) / (4 * Γ)) ∧
      ((d : ℝ) ^ (ε / lst22Gamma m) ≤ (d : ℝ) ^ (1 / Γ) / (4 * Γ)) ∧
      lst22RepairedC (Δ - 1) * (2 : ℝ) ^ (1 / lst22Gamma (Δ - 1)) ≤ lst22RepairedC Δ / 8 ∧
      lst22RepairedC m * (15 : ℝ) ^ (1 / lst22Gamma m) ≤ lst22RepairedC Δ / 8 := by
  dsimp only
  set Γ := lst22Gamma Δ
  set m := (Δ - 1) / 2
  set ε := lst22Eps Δ
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
  have hgam_ge100 : 100 < Γ := by
    have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1024 : (2 : ℝ) ^ 10 ≤ (Δ : ℝ) := by exact_mod_cast (by omega : 1024 ≤ Δ)
    have hlog_ge : 10 * Real.log 2 ≤ Real.log (Δ : ℝ) := by
      calc 10 * Real.log 2 = Real.log ((2 : ℝ) ^ 10) := by rw [Real.log_pow]; norm_num
        _ ≤ Real.log (Δ : ℝ) := Real.log_le_log (by positivity) h1024
    have h10_exp : 10 * Real.log 2 ≤ (Real.log (Δ : ℝ)) ^ 2 / (10 * Real.log 2) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith only [hlog_ge, hln2_pos]
    have h2_10 : (1024 : ℝ) = Real.exp (10 * Real.log 2) := by
      rw [show (10 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ 10) by rw [Real.log_pow]; norm_num,
        Real.exp_log (by positivity)]
      norm_num
    have hexp := Real.exp_le_exp.mpr h10_exp
    rw [← h2_10] at hexp
    change (1024 : ℝ) ≤ Γ at hexp
    linarith
  have hgam_pos : 0 < Γ := by linarith
  have hm_ge512 : 512 ≤ m := by dsimp only [m]; omega
  have hclog_ge : 11 ≤ Nat.clog 2 Δ := by
    by_contra hlt
    have hle10 : Nat.clog 2 Δ ≤ 10 := by omega
    have hpow := Nat.le_pow_clog (by omega : 1 < 2) Δ
    have hle : 2 ^ Nat.clog 2 Δ ≤ 2 ^ 10 := Nat.pow_le_pow_right (by omega) hle10
    omega
  have hclog_ge_log : Real.log (Δ : ℝ) / Real.log 2 ≤ (Nat.clog 2 Δ : ℝ) := by
    rw [div_le_iff₀ hln2_pos]
    have hpow : (Δ : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 Δ) := by
      exact_mod_cast Nat.le_pow_clog (by omega : 1 < 2) Δ
    have h1 := Real.log_le_log hΔ_pos hpow
    rw [Real.log_pow] at h1
    exact h1
  have hlog2_d_gt : (Δ : ℝ) * (Nat.clog 2 Δ : ℝ) * Γ < Real.log (d : ℝ) / Real.log 2 := by
    have hC_pos : 0 < lst22RepairedC Δ := by unfold lst22RepairedC; positivity
    have hd_pos : 0 < (d : ℝ) := hC_pos.trans hd
    have h1 := Real.log_lt_log hC_pos hd
    unfold lst22RepairedC at h1
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _).ne',
      Real.log_rpow (by norm_num)] at h1
    rw [lt_div_iff₀ hln2_pos]
    linarith
  have hlog_ge10 : 10 ≤ Real.log (Δ : ℝ) / Real.log 2 := by
    rw [le_div_iff₀ hln2_pos]
    have h1024 : (2 : ℝ) ^ 10 ≤ (Δ : ℝ) := by exact_mod_cast (by omega : 1024 ≤ Δ)
    have h1 := Real.log_le_log (by positivity) h1024
    rw [Real.log_pow] at h1
    simpa using h1
  have heps_pos : 0 < ε := by
    dsimp only [ε]; unfold lst22Eps
    exact div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < Δ))) (by positivity)
  have heps_lt_half : ε < 1 / 2 := lst22_eps_lt_half hΔ
  have hd_pos : 0 < (d : ℝ) := by
    have : 0 < lst22RepairedC Δ := by unfold lst22RepairedC; positivity
    exact this.trans hd
  have hgam_m_ge : 274 < lst22Gamma m := by
    have h512 : Real.log 512 = 9 * Real.log 2 := by
      rw [show (512 : ℝ) = (2 : ℝ) ^ 9 by norm_num, Real.log_pow]; norm_num
    have hexp_eq : lst22Gamma 512 = (2 : ℝ) ^ (81 / 10 : ℝ) := by
      unfold lst22Gamma
      rw [Nat.cast_ofNat, h512, Real.rpow_def_of_pos (by norm_num)]
      congr 1; field_simp; ring
    have h274_pow : (274 : ℝ) ^ 10 < (2 : ℝ) ^ 81 := by norm_num
    have h274_r : (274 : ℝ) ^ 10 < ((2 : ℝ) ^ (81 / 10 : ℝ)) ^ 10 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (81 / 10 : ℝ)) 10, ← Real.rpow_mul (by norm_num)]
      norm_num
    have h512_gt : 274 < lst22Gamma 512 := by
      rw [hexp_eq]; exact lt_of_pow_lt_pow_left₀ 10 (Real.rpow_nonneg (by norm_num) _) h274_r
    exact h512_gt.trans_le (lst22_gamma_mono (by omega) hm_ge512)
  have hd_eps : 16 ≤ (d : ℝ) ^ ε := by
    have hprod : 4 ≤ ε * (Real.log (d : ℝ) / Real.log 2) := by
      have heps_eq : ε * (Δ : ℝ) = Real.log (Δ : ℝ) / Real.log 2 := by
        dsimp only [ε]; unfold lst22Eps; field_simp
      have hmul : ε * ((Δ : ℝ) * (Nat.clog 2 Δ : ℝ) * Γ) ≤ ε * (Real.log (d : ℝ) / Real.log 2) :=
        mul_le_mul_of_nonneg_left hlog2_d_gt.le heps_pos.le
      have hl : ε * ((Δ : ℝ) * (Nat.clog 2 Δ : ℝ) * Γ) =
          (Real.log (Δ : ℝ) / Real.log 2) * (Nat.clog 2 Δ : ℝ) * Γ := by
        calc ε * ((Δ : ℝ) * (Nat.clog 2 Δ : ℝ) * Γ) = (ε * (Δ : ℝ)) * (Nat.clog 2 Δ : ℝ) * Γ := by ring
          _ = _ := by rw [heps_eq]
      rw [hl] at hmul
      have hclog_r : (11 : ℝ) ≤ (Nat.clog 2 Δ : ℝ) := by exact_mod_cast hclog_ge
      have hlc : 110 ≤ (Real.log (Δ : ℝ) / Real.log 2) * (Nat.clog 2 Δ : ℝ) := by nlinarith
      nlinarith
    have h16_eq : (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
    rw [h16_eq, Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos hd_pos]
    apply Real.exp_le_exp.mpr
    have hmul_ln2 := mul_le_mul_of_nonneg_right hprod hln2_pos.le
    have hlhs : 4 * Real.log 2 = Real.log 2 * 4 := by ring
    have hrhs : ε * (Real.log (d : ℝ) / Real.log 2) * Real.log 2 = Real.log (d : ℝ) * ε := by
      field_simp
    linarith
  have hd_1eps : 20 ≤ (d : ℝ) ^ (1 - ε) := by
    have hd_sqrt : (d : ℝ) ^ (1 / 2 : ℝ) ≤ (d : ℝ) ^ (1 - ε) := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by
        have hc8 : 8 ≤ lst22RepairedC Δ := lst22_repairedC_ge_eight (by omega)
        linarith
      exact Real.rpow_le_rpow_of_exponent_le hd1 (by linarith)
    have h20 : (400 : ℝ) ≤ (d : ℝ) := by
      have hc400 : 400 ≤ lst22RepairedC Δ := lst22_repairedC_ge_400 hΔ
      linarith
    have hsq20 : (20 : ℝ) ≤ (d : ℝ) ^ (1 / 2 : ℝ) := by
      have hpow : (20 : ℝ) ^ 2 ≤ ((d : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
        nth_rw 2 [← Real.rpow_natCast _ 2]
        rw [← Real.rpow_mul hd_pos.le,
          show (1 / 2 : ℝ) * (2 : Nat) = 1 by norm_num, Real.rpow_one]
        linarith
      exact le_of_pow_le_pow_left₀ (by omega) (by positivity) hpow
    exact hsq20.trans hd_sqrt
  have h12 : ((d / 2 : Nat) : ℝ) ^ (1 / Γ) ≤ (d : ℝ) ^ (1 / Γ) * (1 - 1 / (2 * Γ)) := by
    have hd2_le : ((d / 2 : Nat) : ℝ) ≤ (d : ℝ) / 2 := by
      have : ((d / 2 : Nat) : ℝ) * 2 ≤ (d : ℝ) := by exact_mod_cast (by omega : (d / 2) * 2 ≤ d)
      linarith
    have hs1 : ((d / 2 : Nat) : ℝ) ^ (1 / Γ) ≤ ((d : ℝ) * (1 / 2 : ℝ)) ^ (1 / Γ) := by
      rw [← div_eq_mul_one_div]
      exact Real.rpow_le_rpow (by positivity) hd2_le (by positivity)
    rw [Real.mul_rpow hd_pos.le (by norm_num)] at hs1
    have hhalf := lst22_one_sub_neg_rpow_half_ge
      (by positivity : 0 ≤ 1 / Γ) (by rw [div_le_iff₀ hgam_pos]; linarith)
    have hdiv_eq : 1 - 1 / Γ / 2 = 1 - 1 / (2 * Γ) := by ring
    rw [hdiv_eq] at hhalf
    exact hs1.trans (mul_le_mul_of_nonneg_left hhalf (Real.rpow_nonneg hd_pos.le _))
  have hlog_4gam_le : Real.log (4 * Γ) / Real.log 2 ≤ 2 + (Real.log (Δ : ℝ) / Real.log 2) ^ 2 / 10 := by
    rw [div_le_iff₀ hln2_pos]
    have hgam_eq : Real.log Γ = (Real.log (Δ : ℝ)) ^ 2 / (10 * Real.log 2) := by
      unfold Γ lst22Gamma; rw [Real.log_exp]
    rw [Real.log_mul (by norm_num) hgam_pos.ne',
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, hgam_eq]
    field_simp; ring_nf; linarith
  have h13 : (d : ℝ) ^ ((1 - ε) / lst22Gamma (Δ - 1)) ≤ (d : ℝ) ^ (1 / Γ) / (4 * Γ) := by
    have hstep := lst22_gamma_step_ratio_ge hΔ
    have hgam1_pos : 0 < lst22Gamma (Δ - 1) := lst22_gamma_pos _
    have hgam1_le : lst22Gamma (Δ - 1) ≤ Γ := lst22_gamma_mono (by omega) (by omega)
    have h1_le_1 : (1 - ε / 2) / lst22Gamma (Δ - 1) ≤ 1 / Γ := by
      rw [div_le_div_iff₀ hgam1_pos hgam_pos]
      have := mul_le_mul_of_nonneg_left hstep hgam_pos.le
      rw [mul_div_cancel₀ _ hgam_pos.ne'] at this
      linarith
    have hrhs_cmp : (2 / ε) * lst22Gamma (Δ - 1) * (Real.log (4 * Γ) / Real.log 2) ≤
        Real.log (d : ℝ) / Real.log 2 := by
      set L := Real.log (Δ : ℝ) / Real.log 2
      have hL10 : 10 ≤ L := hlog_ge10
      have hL_pos : 0 < L := by linarith
      have heps_eq : 2 / ε = 2 * (Δ : ℝ) / L := by
        unfold ε lst22Eps L; field_simp
      have hpoly : 2 / L * (2 + L ^ 2 / 10) ≤ L := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hL_pos]
        nlinarith
      calc (2 / ε) * lst22Gamma (Δ - 1) * (Real.log (4 * Γ) / Real.log 2)
          ≤ (2 * (Δ : ℝ) / L) * Γ * (2 + L ^ 2 / 10) := by
            have ha : (2 / ε) * lst22Gamma (Δ - 1) ≤ (2 * (Δ : ℝ) / L) * Γ := by
              rw [heps_eq]; exact mul_le_mul_of_nonneg_left hgam1_le (by positivity)
            exact mul_le_mul ha hlog_4gam_le (by positivity [Real.log_pos (by linarith : 1 < 4 * Γ)]) (by positivity)
        _ = (Δ : ℝ) * Γ * (2 / L * (2 + L ^ 2 / 10)) := by ring
        _ ≤ (Δ : ℝ) * Γ * L := mul_le_mul_of_nonneg_left hpoly (by positivity)
        _ ≤ (Δ : ℝ) * (Nat.clog 2 Δ : ℝ) * Γ := by
            have := mul_le_mul_of_nonneg_left hclog_ge_log (by positivity : 0 ≤ (Δ : ℝ) * Γ)
            linarith
        _ ≤ Real.log (d : ℝ) / Real.log 2 := hlog2_d_gt.le
    have hlog_d_pos : 0 < Real.log (d : ℝ) := by
      rw [lt_div_iff₀ hln2_pos] at hlog2_d_gt
      exact lt_trans (by positivity) hlog2_d_gt
    have hexp_cmp : (1 - ε) / lst22Gamma (Δ - 1) ≤
        1 / Γ - Real.log (4 * Γ) / Real.log (d : ℝ) := by
      have hdiff : Real.log (4 * Γ) / Real.log (d : ℝ) ≤ ε / (2 * lst22Gamma (Δ - 1)) := by
        rw [div_le_div_iff₀ hlog_d_pos (by positivity)]
        have h1 : (Real.log (4 * Γ) / Real.log 2) * (2 / ε * lst22Gamma (Δ - 1)) ≤
            (Real.log (d : ℝ) / Real.log 2) := by linarith
        have hmul := mul_le_mul_of_nonneg_right h1 (mul_nonneg hln2_pos.le heps_pos.le)
        have heq1 : (Real.log (4 * Γ) / Real.log 2) * (2 / ε * lst22Gamma (Δ - 1)) * (Real.log 2 * ε) =
            Real.log (4 * Γ) * (2 * lst22Gamma (Δ - 1)) := by
          field_simp
        have heq2 : (Real.log (d : ℝ) / Real.log 2) * (Real.log 2 * ε) = ε * Real.log (d : ℝ) := by
          field_simp
        linarith
      have hsplit : (1 - ε) / lst22Gamma (Δ - 1) =
          (1 - ε / 2) / lst22Gamma (Δ - 1) - ε / (2 * lst22Gamma (Δ - 1)) := by field_simp; ring
      linarith
    rw [le_div_iff₀ (by positivity : 0 < 4 * Γ)]
    rw [Real.rpow_def_of_pos hd_pos, Real.rpow_def_of_pos hd_pos]
    have h4g_eq : 4 * Γ = Real.exp (Real.log (4 * Γ)) := (Real.exp_log (by positivity)).symm
    conv_lhs => rw [mul_comm, h4g_eq, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have heq : Real.log (d : ℝ) * ((1 - ε) / lst22Gamma (Δ - 1)) + Real.log (4 * Γ) ≤
        Real.log (d : ℝ) * (1 / Γ) := by
      have hm := mul_le_mul_of_nonneg_left hexp_cmp hlog_d_pos.le
      rw [mul_sub, mul_div_cancel₀ _ hlog_d_pos.ne'] at hm
      linarith
    linarith
  have h14 : (d : ℝ) ^ (ε / lst22Gamma m) ≤ (d : ℝ) ^ (1 / Γ) / (4 * Γ) := by
    have hstep := lst22_gamma_half_ratio_ge hΔ
    have hgam_m_pos : 0 < lst22Gamma m := lst22_gamma_pos _
    have hgam_m_le : lst22Gamma m ≤ Γ := lst22_gamma_mono (by omega) (by dsimp only [m]; omega)
    have h5_4_le : (5 / 4 : ℝ) * ε / lst22Gamma m ≤ 1 / Γ := by
      have hdiv := div_le_div_of_nonneg_right hstep hgam_m_pos.le
      have heq_r : (lst22Gamma m / Γ) / lst22Gamma m = 1 / Γ := by field_simp
      linarith
    have hrhs_cmp : (4 / ε) * lst22Gamma m * (Real.log (4 * Γ) / Real.log 2) ≤
        Real.log (d : ℝ) / Real.log 2 := by
      set L := Real.log (Δ : ℝ) / Real.log 2
      have hL10 : 10 ≤ L := hlog_ge10
      have hL_pos : 0 < L := by linarith
      have heps_eq : 4 / ε = 4 * (Δ : ℝ) / L := by
        unfold ε lst22Eps L; field_simp
      have hpoly : 4 / L * (2 + L ^ 2 / 10) ≤ L := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hL_pos]
        nlinarith
      calc (4 / ε) * lst22Gamma m * (Real.log (4 * Γ) / Real.log 2)
          ≤ (4 * (Δ : ℝ) / L) * Γ * (2 + L ^ 2 / 10) := by
            have ha : (4 / ε) * lst22Gamma m ≤ (4 * (Δ : ℝ) / L) * Γ := by
              rw [heps_eq]; exact mul_le_mul_of_nonneg_left hgam_m_le (by positivity)
            exact mul_le_mul ha hlog_4gam_le (by positivity [Real.log_pos (by linarith : 1 < 4 * Γ)]) (by positivity)
        _ = (Δ : ℝ) * Γ * (4 / L * (2 + L ^ 2 / 10)) := by ring
        _ ≤ (Δ : ℝ) * Γ * L := mul_le_mul_of_nonneg_left hpoly (by positivity)
        _ ≤ (Δ : ℝ) * (Nat.clog 2 Δ : ℝ) * Γ := by
            have := mul_le_mul_of_nonneg_left hclog_ge_log (by positivity : 0 ≤ (Δ : ℝ) * Γ)
            linarith
        _ ≤ Real.log (d : ℝ) / Real.log 2 := hlog2_d_gt.le
    have hlog_d_pos : 0 < Real.log (d : ℝ) := by
      rw [lt_div_iff₀ hln2_pos] at hlog2_d_gt
      exact lt_trans (by positivity) hlog2_d_gt
    have hexp_cmp : ε / lst22Gamma m ≤ 1 / Γ - Real.log (4 * Γ) / Real.log (d : ℝ) := by
      have hdiff : Real.log (4 * Γ) / Real.log (d : ℝ) ≤ ε / (4 * lst22Gamma m) := by
        rw [div_le_div_iff₀ hlog_d_pos (by positivity)]
        have h1 : (Real.log (4 * Γ) / Real.log 2) * (4 / ε * lst22Gamma m) ≤
            (Real.log (d : ℝ) / Real.log 2) := by linarith
        have := mul_le_mul_of_nonneg_right h1 (mul_nonneg hln2_pos.le heps_pos.le)
        have heq1 : (Real.log (4 * Γ) / Real.log 2) * (4 / ε * lst22Gamma m) * (Real.log 2 * ε) =
            Real.log (4 * Γ) * (4 * lst22Gamma m) := by
          field_simp
        have heq2 : (Real.log (d : ℝ) / Real.log 2) * (Real.log 2 * ε) = ε * Real.log (d : ℝ) := by
          field_simp
        rw [heq1, heq2] at this
        exact this
      have hsplit : ε / lst22Gamma m =
          (5 / 4 : ℝ) * ε / lst22Gamma m - ε / (4 * lst22Gamma m) := by field_simp; ring
      linarith
    rw [le_div_iff₀ (by positivity : 0 < 4 * Γ)]
    rw [Real.rpow_def_of_pos hd_pos, Real.rpow_def_of_pos hd_pos]
    have h4g_eq : 4 * Γ = Real.exp (Real.log (4 * Γ)) := (Real.exp_log (by positivity)).symm
    conv_lhs => rw [mul_comm, h4g_eq, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have heq : Real.log (d : ℝ) * (ε / lst22Gamma m) + Real.log (4 * Γ) ≤
        Real.log (d : ℝ) * (1 / Γ) := by
      have hm := mul_le_mul_of_nonneg_left hexp_cmp hlog_d_pos.le
      rw [mul_sub, mul_div_cancel₀ _ hlog_d_pos.ne'] at hm
      linarith
    linarith
  have hC1 : lst22RepairedC (Δ - 1) * (2 : ℝ) ^ (1 / lst22Gamma (Δ - 1)) ≤ lst22RepairedC Δ / 8 := by
    unfold lst22RepairedC
    have hgam1_ge : 1 ≤ lst22Gamma (Δ - 1) := lst22_gamma_ge_one _
    have h1_gam : 1 / lst22Gamma (Δ - 1) ≤ 1 := div_le_one_of_le₀ hgam1_ge (by linarith)
    have hclog_m : Nat.clog 2 (Δ - 1) ≤ Nat.clog 2 Δ := by
      exact Nat.clog_mono_right 2 (by omega)
    have hgam1_le : lst22Gamma (Δ - 1) ≤ Γ := lst22_gamma_mono (by omega) (by omega)
    have hexp_le : (((Δ - 1 : Nat) : ℝ) * (Nat.clog 2 (Δ - 1) : ℝ) * lst22Gamma (Δ - 1)) +
        1 / lst22Gamma (Δ - 1) + 3 ≤ (Δ : ℝ) * (Nat.clog 2 Δ : ℝ) * Γ := by
      have hΔ1_r : ((Δ - 1 : Nat) : ℝ) ≤ (Δ : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ Δ), Nat.cast_one]
      have hcl_r : (Nat.clog 2 (Δ - 1) : ℝ) ≤ (Nat.clog 2 Δ : ℝ) := by exact_mod_cast hclog_m
      have hcl_ge11 : (11 : ℝ) ≤ (Nat.clog 2 Δ : ℝ) := by exact_mod_cast hclog_ge
      have hΔ1_r' : 0 ≤ ((Δ : ℝ) - 1) := by
        linarith [show (1025 : ℝ) ≤ (Δ : ℝ) from by exact_mod_cast hΔ]
      have hcl1_nn : 0 ≤ (Nat.clog 2 (Δ - 1) : ℝ) := by positivity
      have hm12 : ((Δ - 1 : Nat) : ℝ) * (Nat.clog 2 (Δ - 1) : ℝ) ≤
          ((Δ : ℝ) - 1) * (Nat.clog 2 Δ : ℝ) :=
        mul_le_mul hΔ1_r hcl_r hcl1_nn hΔ1_r'
      have hm123 : ((Δ - 1 : Nat) : ℝ) * (Nat.clog 2 (Δ - 1) : ℝ) * lst22Gamma (Δ - 1) ≤
          ((Δ : ℝ) - 1) * (Nat.clog 2 Δ : ℝ) * Γ :=
        mul_le_mul hm12 hgam1_le (lst22_gamma_pos _).le (mul_nonneg hΔ1_r' (Nat.cast_nonneg _))
      have hsub_add : ((Δ : ℝ) - 1) * (Nat.clog 2 Δ : ℝ) * Γ + 4 ≤
          (Δ : ℝ) * (Nat.clog 2 Δ : ℝ) * Γ := by
        have : 11 ≤ (Nat.clog 2 Δ : ℝ) * Γ := by nlinarith
        linarith
      linarith
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp_le
    rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num)] at hpow
    have h2cube : (2 : ℝ) ^ (3 : ℝ) = 8 := by norm_num
    calc 2 * (2 : ℝ) ^ (((Δ - 1 : Nat) : ℝ) * (Nat.clog 2 (Δ - 1) : ℝ) * lst22Gamma (Δ - 1)) *
          (2 : ℝ) ^ (1 / lst22Gamma (Δ - 1))
        = 1 / 4 * ((2 : ℝ) ^ (((Δ - 1 : Nat) : ℝ) * (Nat.clog 2 (Δ - 1) : ℝ) *
            lst22Gamma (Δ - 1)) * (2 : ℝ) ^ (1 / lst22Gamma (Δ - 1)) * (2 : ℝ) ^ (3 : ℝ)) := by
          rw [h2cube]; ring
      _ ≤ 1 / 4 * (2 : ℝ) ^ ((Δ : ℝ) * (Nat.clog 2 Δ : ℝ) * Γ) :=
          mul_le_mul_of_nonneg_left hpow (by norm_num)
      _ = 2 * (2 : ℝ) ^ ((Δ : ℝ) * (Nat.clog 2 Δ : ℝ) * Γ) / 8 := by ring
  have hCm : lst22RepairedC m * (15 : ℝ) ^ (1 / lst22Gamma m) ≤ lst22RepairedC Δ / 8 :=
    lst22_repairedC_hCm hΔ
  exact ⟨hd_eps, hd_1eps, h12, h13, h14, hC1, hCm⟩

private theorem lst22_gamma_16_le_repairedC {Δ : Nat} (hΔ : 1025 ≤ Δ) :
    16 * lst22Gamma Δ ≤ lst22RepairedC Δ := by
  set Γ := lst22Gamma Δ
  have hln2_half : (1 / 2 : ℝ) < Real.log 2 := by
    linarith [lst22_log_two_rat_bounds.1]
  have hgam_pos : 0 < Γ := lst22_gamma_pos Δ
  have hgam_ge1 : 1 ≤ Γ := lst22_gamma_ge_one Δ
  have hexp : Γ * Real.log 2 + 1 ≤ (2 : ℝ) ^ Γ := by
    have h1 := Real.add_one_le_exp (Γ * Real.log 2)
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm (Real.log 2) Γ]
    linarith
  have hgam_2 : Γ ≤ 2 * (2 : ℝ) ^ Γ := by nlinarith
  have hclog_ge : 11 ≤ Nat.clog 2 Δ := by
    by_contra hlt
    have hle10 : Nat.clog 2 Δ ≤ 10 := by omega
    have hpow := Nat.le_pow_clog (by omega : 1 < 2) Δ
    have hle : 2 ^ Nat.clog 2 Δ ≤ 2 ^ 10 := Nat.pow_le_pow_right (by omega) hle10
    omega
  have hexp_le : Γ + 4 ≤ (Δ : ℝ) * (Nat.clog 2 Δ : ℝ) * Γ := by
    have hΔr : (1025 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
    have hcr : (11 : ℝ) ≤ (Nat.clog 2 Δ : ℝ) := by exact_mod_cast hclog_ge
    have hΔc : 11275 ≤ (Δ : ℝ) * (Nat.clog 2 Δ : ℝ) := by nlinarith
    nlinarith
  have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp_le
  rw [Real.rpow_add (by norm_num)] at hpow
  have h24 : (2 : ℝ) ^ (4 : ℝ) = 16 := by norm_num
  unfold lst22RepairedC
  calc 16 * Γ
      ≤ 16 * (2 * (2 : ℝ) ^ Γ) := by linarith
    _ = 2 * ((2 : ℝ) ^ Γ * 16) := by ring
    _ = 2 * ((2 : ℝ) ^ Γ * (2 : ℝ) ^ (4 : ℝ)) := by rw [h24]
    _ ≤ 2 * (2 : ℝ) ^ ((Δ : ℝ) * (Nat.clog 2 Δ : ℝ) * Γ) := by linarith

private theorem exists_nat_floor_real {x : ℝ} (hx : 0 ≤ x) :
    ∃ t : Nat, (t : ℝ) ≤ x ∧ x < (t : ℝ) + 1 := by
  refine ⟨Nat.floor x, Nat.floor_le hx, Nat.lt_floor_add_one x⟩

private def chunkList {α : Type*} (t : Nat) (_ht : 0 < t) : List α → List (List α)
  | [] => []
  | x :: xs => (x :: xs).take t :: chunkList t _ht ((x :: xs).drop t)
  termination_by xs => xs.length
  decreasing_by
    simp only [List.length_drop, List.length_cons]
    omega

private theorem chunkList_spec {α : Type*} (t : Nat) (ht : 0 < t) (xs : List α) :
    ∀ ch ∈ chunkList t ht xs, ch ≠ [] ∧ ch.length ≤ t := by
  induction xs using chunkList.induct t ht with
  | case1 =>
      intro ch hch
      rw [chunkList] at hch
      cases hch
  | case2 x xs ih =>
      intro ch hch
      rw [chunkList] at hch
      simp only [List.mem_cons] at hch
      rcases hch with rfl | hrest
      · constructor
        · intro h0
          have hl := congrArg List.length h0
          simp only [List.length_take, List.length_cons, List.length_nil] at hl
          omega
        · simp only [List.length_take]
          exact Nat.min_le_left _ _
      · exact ih ch hrest

private theorem chunkList_flatten {α : Type*} (t : Nat) (ht : 0 < t) (xs : List α) :
    (chunkList t ht xs).flatten = xs := by
  induction xs using chunkList.induct t ht with
  | case1 => rw [chunkList]; simp
  | case2 x xs ih =>
      rw [chunkList]
      simp only [List.flatten_cons, ih, List.take_append_drop]

private theorem chunkList_length_mul_le {α : Type*} (t : Nat) (ht : 0 < t) (xs : List α) :
    (chunkList t ht xs).length * t ≤ xs.length + t := by
  induction xs using chunkList.induct t ht with
  | case1 =>
      rw [chunkList]
      simp
  | case2 x xs ih =>
      rw [chunkList]
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      by_cases hle : (x :: xs).length ≤ t
      · have hdrop : (x :: xs).drop t = [] := List.drop_eq_nil_of_le hle
        rw [hdrop, chunkList]
        simp only [List.length_nil, Nat.zero_mul, zero_add]
        omega
      · have hsub : ((x :: xs).drop t).length + t = xs.length + 1 := by
          simp only [List.length_drop, List.length_cons] at *; omega
        omega

private theorem pairwise_chunkList_of_pairwise {α : Type*} (t : Nat) (ht : 0 < t)
    {R : α → α → Prop} {xs : List α} (hxs : xs.Pairwise R) :
    (chunkList t ht xs).Pairwise (fun c₁ c₂ => ∀ x ∈ c₁, ∀ y ∈ c₂, R x y) ∧
    (∀ c ∈ chunkList t ht xs, c.Pairwise R) := by
  induction xs using chunkList.induct t ht with
  | case1 => rw [chunkList]; simp
  | case2 x xs ih =>
      rw [chunkList]
      have hxs' : ((x :: xs).take t ++ (x :: xs).drop t).Pairwise R := by
        simpa only [List.take_append_drop] using hxs
      have hsplit := List.pairwise_append.mp hxs'
      obtain ⟨hpw_chunks, hpw_inner⟩ := ih hsplit.2.1
      constructor
      · rw [List.pairwise_cons]
        refine ⟨fun c₂ hc₂ a ha b hb => ?_, hpw_chunks⟩
        have hb_rest : b ∈ (x :: xs).drop t := by
          rw [← chunkList_flatten t ht ((x :: xs).drop t)]
          exact List.mem_flatten.mpr ⟨c₂, hc₂, hb⟩
        exact hsplit.2.2 a ha b hb_rest
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact hsplit.1
        · exact hpw_inner c hc

private theorem list_pairwise_disjoint_of_nodup {ι : Type} (P : Finset (Finset ι))
    (hP : (P : Set (Finset ι)).PairwiseDisjoint id) :
    P.toList.Pairwise Disjoint := by
  have h : ∀ xs : List (Finset ι), xs.Nodup → (∀ A ∈ xs, A ∈ P) → xs.Pairwise Disjoint := by
    intro xs hnd hmem
    induction xs with
    | nil => simp
    | cons a as ih =>
        rw [List.nodup_cons] at hnd
        rw [List.pairwise_cons]
        refine ⟨fun b hb => hP (hmem a List.mem_cons_self)
          (hmem b (List.mem_cons_of_mem a hb)) (fun heq => hnd.1 (heq ▸ hb)),
          ih hnd.2 fun b hb => hmem b (List.mem_cons_of_mem a hb)⟩
  exact h P.toList (Finset.nodup_toList P) (fun A hA => Finset.mem_toList.mp hA)

/-- Predicate for a pairwise-disjoint higher-depth Phase-1 packing of `S` at target size `d`: every
block `A ∈ pack` is nonempty with `A.card ≤ 2 · d^{1 - ε}` and `|∑ i ∈ A, α i| ≤ A.card / d`. -/
def IsHigherPhase1Pack {ι : Type} (α : ι → ℚ) (d : Nat) (ε : ℝ) (S : Finset ι)
    (pack : Finset (Finset ι)) : Prop :=
  (∀ A ∈ pack, A ⊆ S ∧ A.Nonempty ∧ (A.card : ℝ) ≤ 2 * (d : ℝ) ^ (1 - ε) ∧
    |∑ i ∈ A, (α i : ℝ)| ≤ (A.card : ℝ) / (d : ℝ)) ∧
  (pack : Set (Finset ι)).PairwiseDisjoint id

/-- Predicate for a pairwise-disjoint higher-depth Phase-2 packing of `S₁` at target size `d`: every
block `B ∈ pack` is nonempty with `B.card ≤ 4 · d^ε` and `|∑ i ∈ B, α i| ≤ 4 / d^{1 - ε}`. -/
def IsHigherPhase2Pack {ι : Type} (α : ι → ℚ) (d : Nat) (ε : ℝ) (S₁ : Finset ι)
    (pack : Finset (Finset ι)) : Prop :=
  (∀ B ∈ pack, B ⊆ S₁ ∧ B.Nonempty ∧ (B.card : ℝ) ≤ 4 * (d : ℝ) ^ ε ∧
    |∑ i ∈ B, (α i : ℝ)| ≤ 4 / (d : ℝ) ^ (1 - ε)) ∧
  (pack : Set (Finset ι)).PairwiseDisjoint id

private theorem exists_max_higher_phase1_pack {ι : Type} [DecidableEq ι] (α : ι → ℚ) (d : Nat)
    (ε : ℝ) (S : Finset ι) :
    ∃ 𝒫₁ : Finset (Finset ι), IsHigherPhase1Pack α d ε S 𝒫₁ ∧
      ∀ T ⊆ S \ 𝒫₁.biUnion id, T.Nonempty → (T.card : ℝ) ≤ 2 * (d : ℝ) ^ (1 - ε) →
        (T.card : ℝ) / (d : ℝ) < |∑ i ∈ T, (α i : ℝ)| := by
  classical
  let valid := S.powerset.powerset.filter fun pack : Finset (Finset ι) =>
    (∀ A ∈ pack, A ⊆ S ∧ A.Nonempty ∧ (A.card : ℝ) ≤ 2 * (d : ℝ) ^ (1 - ε) ∧
      |∑ i ∈ A, (α i : ℝ)| ≤ (A.card : ℝ) / (d : ℝ)) ∧
    (pack : Set (Finset ι)).PairwiseDisjoint id
  have hne_valid : valid.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
      fun _ h => absurd h (Finset.notMem_empty _),
      by rw [Finset.coe_empty]; exact Set.pairwiseDisjoint_empty⟩⟩
  obtain ⟨𝒫₁, h𝒫₁_mem, h𝒫₁_max⟩ := Finset.exists_max_image valid
    (fun pack : Finset (Finset ι) => (pack.biUnion id).card) hne_valid
  have hP1_cond := (Finset.mem_filter.mp h𝒫₁_mem).2
  refine ⟨𝒫₁, hP1_cond, fun T hTS hTne hTcard => ?_⟩
  by_contra hnot
  have hTle : |∑ i ∈ T, (α i : ℝ)| ≤ (T.card : ℝ) / (d : ℝ) := le_of_not_gt hnot
  have hT_sub_S : T ⊆ S := hTS.trans Finset.sdiff_subset
  have hT_disj : ∀ A ∈ 𝒫₁, Disjoint T A := fun A hA => by
    rw [Finset.disjoint_left]
    intro i hiT hiA
    exact (Finset.mem_sdiff.mp (hTS hiT)).2 (Finset.mem_biUnion.mpr ⟨A, hA, hiA⟩)
  let 𝒫₁' := insert T 𝒫₁
  have h𝒫₁'_mem : 𝒫₁' ∈ valid := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_, ?_⟩
    · intro A hA
      rcases Finset.mem_insert.mp hA with rfl | hA
      · exact Finset.mem_powerset.mpr hT_sub_S
      · exact Finset.mem_powerset.mpr (hP1_cond.1 A hA).1
    · intro A hA
      rcases Finset.mem_insert.mp hA with rfl | hA
      · exact ⟨hT_sub_S, hTne, hTcard, hTle⟩
      · exact hP1_cond.1 A hA
    · rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
      refine ⟨hP1_cond.2, fun A hA _ => hT_disj A (Finset.mem_coe.mp hA)⟩
  have hlt_card : (𝒫₁.biUnion id).card < (𝒫₁'.biUnion id).card := by
    rw [Finset.biUnion_insert, id_eq]
    obtain ⟨i₀, hi₀⟩ := hTne
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_of_subset Finset.subset_union_right]
    exact ⟨i₀, Finset.mem_union_left _ hi₀, (Finset.mem_sdiff.mp (hTS hi₀)).2⟩
  exact absurd (h𝒫₁_max 𝒫₁' h𝒫₁'_mem) (not_le_of_gt hlt_card)

private theorem exists_max_higher_phase2_pack {ι : Type} [DecidableEq ι] (α : ι → ℚ) (d : Nat)
    (ε : ℝ) (S₁ : Finset ι) :
    ∃ 𝒫₂ : Finset (Finset ι), IsHigherPhase2Pack α d ε S₁ 𝒫₂ ∧
      ∀ T ⊆ S₁ \ 𝒫₂.biUnion id, T.Nonempty → (T.card : ℝ) ≤ 4 * (d : ℝ) ^ ε →
        4 / (d : ℝ) ^ (1 - ε) < |∑ i ∈ T, (α i : ℝ)| := by
  classical
  let valid := S₁.powerset.powerset.filter fun pack : Finset (Finset ι) =>
    (∀ B ∈ pack, B ⊆ S₁ ∧ B.Nonempty ∧ (B.card : ℝ) ≤ 4 * (d : ℝ) ^ ε ∧
      |∑ i ∈ B, (α i : ℝ)| ≤ 4 / (d : ℝ) ^ (1 - ε)) ∧
    (pack : Set (Finset ι)).PairwiseDisjoint id
  have hne_valid : valid.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
      fun _ h => absurd h (Finset.notMem_empty _),
      by rw [Finset.coe_empty]; exact Set.pairwiseDisjoint_empty⟩⟩
  obtain ⟨𝒫₂, h𝒫₂_mem, h𝒫₂_max⟩ := Finset.exists_max_image valid
    (fun pack : Finset (Finset ι) => (pack.biUnion id).card) hne_valid
  have hP2_cond := (Finset.mem_filter.mp h𝒫₂_mem).2
  refine ⟨𝒫₂, hP2_cond, fun T hTS hTne hTcard => ?_⟩
  by_contra hnot
  have hTle : |∑ i ∈ T, (α i : ℝ)| ≤ 4 / (d : ℝ) ^ (1 - ε) := le_of_not_gt hnot
  have hT_sub_S1 : T ⊆ S₁ := hTS.trans Finset.sdiff_subset
  have hT_disj : ∀ B ∈ 𝒫₂, Disjoint T B := fun B hB => by
    rw [Finset.disjoint_left]
    intro i hiT hiB
    exact (Finset.mem_sdiff.mp (hTS hiT)).2 (Finset.mem_biUnion.mpr ⟨B, hB, hiB⟩)
  let 𝒫₂' := insert T 𝒫₂
  have h𝒫₂'_mem : 𝒫₂' ∈ valid := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_, ?_⟩
    · intro B hB
      rcases Finset.mem_insert.mp hB with rfl | hB
      · exact Finset.mem_powerset.mpr hT_sub_S1
      · exact Finset.mem_powerset.mpr (hP2_cond.1 B hB).1
    · intro B hB
      rcases Finset.mem_insert.mp hB with rfl | hB
      · exact ⟨hT_sub_S1, hTne, hTcard, hTle⟩
      · exact hP2_cond.1 B hB
    · rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
      refine ⟨hP2_cond.2, fun B hB _ => hT_disj B (Finset.mem_coe.mp hB)⟩
  have hlt_card : (𝒫₂.biUnion id).card < (𝒫₂'.biUnion id).card := by
    rw [Finset.biUnion_insert, id_eq]
    obtain ⟨i₀, hi₀⟩ := hTne
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_of_subset Finset.subset_union_right]
    exact ⟨i₀, Finset.mem_union_left _ hi₀, (Finset.mem_sdiff.mp (hTS hi₀)).2⟩
  exact absurd (h𝒫₂_max 𝒫₂' h𝒫₂'_mem) (not_le_of_gt hlt_card)

/-- **`Lemma 28` (`lst22_lemma28_higher_depth_halving`):**
Given preprocessed `S` (`(S.filter (|α ·| < 1/2)).card ≤ 2`, `∀ i ∈ S, |α i| ≤ 1`, `|∑ S| ≤ 1`)
with `S.card ≤ d`, `400 < d`, `16 ≤ d^ε`, and `20 ≤ d^{1-ε}`, after maximal higher-depth Phase-1 and
Phase-2 packings and Lemma 22 balancing steps (`W₁`, `W₂`), the remaining set `S₂ = (S \ W₁) \ W₂`
satisfies `S₂.card ≤ d / 2`. -/
theorem lst22_lemma28_higher_depth_halving {ι : Type} [DecidableEq ι] (α : ι → ℚ) {d : Nat}
    {ε : ℝ} (hd_gt : 400 < d) (hd_eps : 16 ≤ (d : ℝ) ^ ε) (hd_1eps : 20 ≤ (d : ℝ) ^ (1 - ε))
    {S : Finset ι} (hSd : S.card ≤ d)
    (hbnd : ∀ i ∈ S, |α i| ≤ 1) (_hsum : |∑ i ∈ S, α i| ≤ 1)
    (hsmall : (S.filter fun i => |α i| < 1 / 2).card ≤ 2)
    {𝒫₁ : Finset (Finset ι)} (hP1 : IsHigherPhase1Pack α d ε S 𝒫₁)
    (hP1_max : ∀ T ⊆ S \ 𝒫₁.biUnion id, T.Nonempty → (T.card : ℝ) ≤ 2 * (d : ℝ) ^ (1 - ε) →
      (T.card : ℝ) / (d : ℝ) < |∑ i ∈ T, (α i : ℝ)|)
    {W₁ : Finset ι} (hW1_sub : 𝒫₁.biUnion id ⊆ W₁) (_hW1_S : W₁ ⊆ S)
    {𝒫₂ : Finset (Finset ι)} (hP2 : IsHigherPhase2Pack α d ε (S \ W₁) 𝒫₂)
    (hP2_max : ∀ T ⊆ (S \ W₁) \ 𝒫₂.biUnion id, T.Nonempty → (T.card : ℝ) ≤ 4 * (d : ℝ) ^ ε →
      4 / (d : ℝ) ^ (1 - ε) < |∑ i ∈ T, (α i : ℝ)|)
    {W₂ : Finset ι} (hW2_sub : 𝒫₂.biUnion id ⊆ W₂) (_hW2_S1 : W₂ ⊆ S \ W₁)
    (hS2_sum : |∑ i ∈ (S \ W₁) \ W₂, α i| ≤ 1) :
    ((S \ W₁) \ W₂).card ≤ d / 2 := by
  let _ := hP1
  let _ := hP2
  by_contra hgt
  have hd₂_gt : d / 2 < ((S \ W₁) \ W₂).card := lt_of_not_ge hgt
  set S₂ := (S \ W₁) \ W₂
  have hS₂_S : S₂ ⊆ S := (Finset.sdiff_subset).trans Finset.sdiff_subset
  have hsmall₂ : (S₂.filter fun i => |α i| < 1 / 2).card ≤ 2 :=
    (Finset.card_le_card (Finset.filter_subset_filter _ hS₂_S)).trans hsmall
  have hbnd₂ : ∀ i ∈ S₂, |α i| ≤ 1 := fun i hi => hbnd i (hS₂_S hi)
  obtain ⟨hdisj, hunion, hP_nn, hQ_np, hd3P, hd3Q⟩ :=
    lst22_preprocessed_pos_neg_cards α hbnd₂ hS2_sum hsmall₂
  set P := S₂.filter fun i => 0 ≤ α i
  set Q := S₂.filter fun i => α i < 0
  have hPS : P ⊆ S₂ := Finset.filter_subset _ _
  have hQS : Q ⊆ S₂ := Finset.filter_subset _ _
  set d₃ := (S₂.card - 4) / 3
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd3_ge : d / 10 ≤ d₃ := by dsimp only [d₃]; omega
  obtain ⟨t, ht_le_real, hreal_lt_t1⟩ := exists_nat_floor_real
    (by positivity : 0 ≤ 2 * (d : ℝ) ^ (1 - ε))
  have ht2 : 2 ≤ t := by
    have h40 : (40 : ℝ) < (t : ℝ) + 1 := by linarith
    have h40n : 40 ≤ t := by
      have : (39 : ℝ) < (t : ℝ) := by linarith
      exact_mod_cast (show (39 : Nat) < t from by exact_mod_cast this)
    omega
  have ht_pos : (1 : ℝ) < (t : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
    have h39 : (39 : ℝ) < (t : ℝ) := by linarith
    linarith
  have hd1eps_rpow : (d : ℝ) ^ ε * (d : ℝ) ^ (1 - ε) = (d : ℝ) := by
    rw [← Real.rpow_add hd_pos]
    simp
  have hd1eps_le_div16 : (d : ℝ) ^ (1 - ε) ≤ (d : ℝ) / 16 := by
    have hpow_le : (16 : ℝ) * (d : ℝ) ^ (1 - ε) ≤ (d : ℝ) := by
      calc (16 : ℝ) * (d : ℝ) ^ (1 - ε) ≤ (d : ℝ) ^ ε * (d : ℝ) ^ (1 - ε) :=
            mul_le_mul_of_nonneg_right hd_eps (Real.rpow_nonneg hd_pos.le _)
        _ = (d : ℝ) := hd1eps_rpow
    linarith
  have ht2d : t ≤ 2 * d₃ := by
    have h1 : (t : ℝ) ≤ (d : ℝ) / 8 := by linarith
    have h2 : (d : ℝ) / 8 ≤ 2 * ((d / 10 : Nat) : ℝ) := by
      have hdiv : (d : ℝ) ≤ 10 * ((d / 10 : Nat) : ℝ) + 9 := by
        exact_mod_cast (by omega : d ≤ 10 * (d / 10) + 9)
      have hd_r : (400 : ℝ) < (d : ℝ) := by exact_mod_cast hd_gt
      linarith
    have h3 : 2 * ((d / 10 : Nat) : ℝ) ≤ 2 * (d₃ : ℝ) := by
      have : (d / 10 : Nat) ≤ d₃ := hd3_ge
      have : ((d / 10 : Nat) : ℝ) ≤ (d₃ : ℝ) := by exact_mod_cast this
      linarith
    have hr : (t : ℝ) ≤ ((2 * d₃ : Nat) : ℝ) := by push_cast; linarith
    exact_mod_cast hr
  obtain ⟨T, hT_sub, hT_ne, hT_card, hT_sum⟩ := lst22_dirichlet_on_finset α hPS hQS hdisj
    hd3P hd3Q hP_nn hQ_np (fun i hi => hbnd₂ i (hunion ▸ hi)) ht2 ht2d
  have hT_S₂ : T ⊆ S₂ := hunion ▸ hT_sub
  have hT_card_le : (T.card : ℝ) ≤ 2 * (d : ℝ) ^ (1 - ε) := by
    have ht_c : (T.card : ℝ) ≤ (t : ℝ) := by exact_mod_cast hT_card
    exact ht_c.trans ht_le_real
  have hT_sum_lt : |∑ i ∈ T, (α i : ℝ)| < 4 / (d : ℝ) ^ (1 - ε) := by
    have hT_q : |∑ i ∈ T, (α i : ℝ)| ≤ (4 : ℝ) / ((t : ℝ) - 1) := by
      have hr : (|∑ i ∈ T, α i| : ℝ) ≤ ((4 / ((t : ℚ) - 1) : ℚ) : ℝ) := by exact_mod_cast hT_sum
      simpa using hr
    have hden_gt : (d : ℝ) ^ (1 - ε) < (t : ℝ) - 1 := by linarith
    have h4_lt : (4 : ℝ) / ((t : ℝ) - 1) < 4 / (d : ℝ) ^ (1 - ε) :=
      div_lt_div_of_pos_left (by norm_num) (by positivity) hden_gt
    exact hT_q.trans_lt h4_lt
  have hT_P1_sub : T ⊆ S \ 𝒫₁.biUnion id := by
    intro i hi
    have hiS₂ := hT_S₂ hi
    have hiS₁ := (Finset.mem_sdiff.mp hiS₂).1
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hiS₁).1, fun hu =>
      (Finset.mem_sdiff.mp hiS₁).2 (hW1_sub hu)⟩
  have hT_P2_sub : T ⊆ (S \ W₁) \ 𝒫₂.biUnion id := by
    intro i hi
    have hiS₂ := hT_S₂ hi
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hiS₂).1, fun hu =>
      (Finset.mem_sdiff.mp hiS₂).2 (hW2_sub hu)⟩
  by_cases hle4 : (T.card : ℝ) ≤ 4 * (d : ℝ) ^ ε
  · have hstrict := hP2_max T hT_P2_sub hT_ne hle4
    linarith
  · have hgt4 : 4 * (d : ℝ) ^ ε < (T.card : ℝ) := lt_of_not_ge hle4
    have hstrict := hP1_max T hT_P1_sub hT_ne hT_card_le
    have hcmp : 4 / (d : ℝ) ^ (1 - ε) < (T.card : ℝ) / (d : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) hd_pos]
      have hmul := mul_lt_mul_of_pos_right hgt4 (Real.rpow_pos_of_pos hd_pos (1 - ε))
      linarith [hd1eps_rpow]
    linarith

private theorem theorem27_phase1_tree {ι : Type} [DecidableEq ι] (α : ι → ℚ) {Δ n : Nat}
    (hΔ_gt : 1025 ≤ Δ) (hn1 : (1 : ℝ) ≤ (n : ℝ)) {S : Finset ι} (hSn : S.card ≤ n)
    (hbnd : ∀ i ∈ S, |α i| ≤ 1)
    {𝒫₁ : Finset (Finset ι)} (hP1 : IsHigherPhase1Pack α n (lst22Eps Δ) S 𝒫₁)
    {W₁ : Finset ι} (hW1_sub : 𝒫₁.biUnion id ⊆ W₁) (_hW1_S : W₁ ⊆ S)
    (hW1_L1 : ∑ i ∈ W₁ \ 𝒫₁.biUnion id, |α i| ≤ |∑ i ∈ 𝒫₁.biUnion id, α i| + 1)
    (h13 : (n : ℝ) ^ ((1 - lst22Eps Δ) / lst22Gamma (Δ - 1)) ≤
      (n : ℝ) ^ (1 / lst22Gamma Δ) / (4 * lst22Gamma Δ))
    (hC1 : lst22RepairedC (Δ - 1) * (2 : ℝ) ^ (1 / lst22Gamma (Δ - 1)) ≤ lst22RepairedC Δ / 8)
    (ih1 : ∀ (κ : Type) [DecidableEq κ] (β : κ → ℚ) {T : Finset κ}, T.Nonempty →
      ∀ {m' : Nat}, T.card ≤ m' → (∀ x ∈ T, |β x| ≤ 1) → |∑ x ∈ T, β x| ≤ 1 →
      ∃ U : WTree κ, U.ValidOn T ∧ U.depth ≤ Δ - 1 ∧
        (U.nodeBias β : ℝ) ≤ lst22RepairedC (Δ - 1) * (m' : ℝ) ^ (1 / lst22Gamma (Δ - 1)))
    (hW1_ne : W₁.Nonempty) :
    ∃ T₁ : WTree ι, T₁.ValidOn W₁ ∧ T₁.depth ≤ Δ ∧
      (T₁.nodeBias α : ℝ) ≤ lst22RepairedC Δ * (n : ℝ) ^ (1 / lst22Gamma Δ) / (32 * lst22Gamma Δ) := by
  classical
  set Γ := lst22Gamma Δ
  set ε := lst22Eps Δ
  have hn_r_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hgam_pos : 0 < Γ := lst22_gamma_pos Δ
  have hΔ1_ge2 : 2 ≤ Δ - 1 := by omega
  let M₁ : ℝ := lst22RepairedC (Δ - 1) * (2 * (n : ℝ) ^ (1 - ε)) ^ (1 / lst22Gamma (Δ - 1))
  have hM1_eq : M₁ =
      lst22RepairedC (Δ - 1) * (2 : ℝ) ^ (1 / lst22Gamma (Δ - 1)) *
        (n : ℝ) ^ ((1 - ε) / lst22Gamma (Δ - 1)) := by
    dsimp only [M₁]
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hn_r_pos.le _), ← Real.rpow_mul hn_r_pos.le]
    ring_nf
  have hM1_ge3 : 3 ≤ M₁ := by
    have hC_ge8 : 8 ≤ lst22RepairedC (Δ - 1) := lst22_repairedC_ge_eight hΔ1_ge2
    have heps_lt_half := lst22_eps_lt_half hΔ_gt
    have hexp_nn : 0 ≤ (1 - ε) / lst22Gamma (Δ - 1) :=
      div_nonneg (by linarith) (lst22_gamma_pos _).le
    have hnr : 1 ≤ (n : ℝ) ^ ((1 - ε) / lst22Gamma (Δ - 1)) := Real.one_le_rpow hn1 hexp_nn
    have h2r : 1 ≤ (2 : ℝ) ^ (1 / lst22Gamma (Δ - 1)) :=
      Real.one_le_rpow (by norm_num) (by positivity [lst22_gamma_pos (Δ - 1)])
    have hc2 : 8 ≤ lst22RepairedC (Δ - 1) * (2 : ℝ) ^ (1 / lst22Gamma (Δ - 1)) := by nlinarith
    rw [hM1_eq]
    nlinarith
  have hM1_ub : M₁ ≤ lst22RepairedC Δ * (n : ℝ) ^ (1 / Γ) / (32 * Γ) := by
    rw [hM1_eq]
    have hmul := mul_le_mul hC1 h13 (Real.rpow_nonneg hn_r_pos.le _)
      (by unfold lst22RepairedC; positivity)
    exact hmul.trans_eq (by ring)
  let W1' := W₁ \ 𝒫₁.biUnion id
  let K₁ := (𝒫₁.image (fun A => A)) ∪ (W1'.image (fun a => ({a} : Finset ι)))
  have hP1_cov_K : 𝒫₁.biUnion id ∪ W1' = W₁ := Finset.union_sdiff_of_subset hW1_sub
  let P₁k : Finset ι → Finset ι := id
  have hK1_ne : K₁.Nonempty := by
    obtain ⟨i, hi⟩ := hW1_ne
    rw [← hP1_cov_K, Finset.mem_union] at hi
    rcases hi with hbi | hw1'
    · rcases Finset.mem_biUnion.mp hbi with ⟨A, hA, _⟩
      exact ⟨A, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨A, hA, rfl⟩)⟩
    · exact ⟨{i}, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, hw1', rfl⟩)⟩
  have hK1_blk_ne : ∀ B ∈ K₁, (P₁k B).Nonempty := fun B hB => by
    rcases Finset.mem_union.mp hB with hB1 | hB2
    · rcases Finset.mem_image.mp hB1 with ⟨A, hA, rfl⟩; exact (hP1.1 A hA).2.1
    · rcases Finset.mem_image.mp hB2 with ⟨a, _, rfl⟩; exact Finset.singleton_nonempty a
  have hK1_disj : ∀ B₁ ∈ K₁, ∀ B₂ ∈ K₁, B₁ ≠ B₂ → Disjoint (P₁k B₁) (P₁k B₂) := by
    intro B₁ hB1 B₂ hB2 hne
    rcases Finset.mem_union.mp hB1 with hB1a | hB1b <;>
      rcases Finset.mem_union.mp hB2 with hB2a | hB2b
    · rcases Finset.mem_image.mp hB1a with ⟨A₁, hA1, rfl⟩
      rcases Finset.mem_image.mp hB2a with ⟨A₂, hA2, rfl⟩
      exact hP1.2 hA1 hA2 hne
    · rcases Finset.mem_image.mp hB1a with ⟨A₁, hA1, rfl⟩
      rcases Finset.mem_image.mp hB2b with ⟨a₂, ha2, rfl⟩
      dsimp only [P₁k, id_eq]
      rw [Finset.disjoint_singleton_right]
      intro ha1
      exact (Finset.mem_sdiff.mp ha2).2 (Finset.mem_biUnion.mpr ⟨A₁, hA1, ha1⟩)
    · rcases Finset.mem_image.mp hB1b with ⟨a₁, ha1, rfl⟩
      rcases Finset.mem_image.mp hB2a with ⟨A₂, hA2, rfl⟩
      dsimp only [P₁k, id_eq]
      rw [Finset.disjoint_singleton_left]
      intro ha2
      exact (Finset.mem_sdiff.mp ha1).2 (Finset.mem_biUnion.mpr ⟨A₂, hA2, ha2⟩)
    · rcases Finset.mem_image.mp hB1b with ⟨a₁, _, rfl⟩
      rcases Finset.mem_image.mp hB2b with ⟨a₂, _, rfl⟩
      exact Finset.disjoint_singleton.mpr fun h => hne (by subst h; rfl)
  have hK1_cov : K₁.biUnion P₁k = W₁ := by
    rw [← hP1_cov_K]
    ext i
    rw [Finset.mem_biUnion, Finset.mem_union, Finset.mem_biUnion]
    constructor
    · rintro ⟨B, hB, hiB⟩
      rcases Finset.mem_union.mp hB with hB1 | hB2
      · rcases Finset.mem_image.mp hB1 with ⟨A, hA, rfl⟩; exact Or.inl ⟨A, hA, hiB⟩
      · rcases Finset.mem_image.mp hB2 with ⟨a, ha, rfl⟩
        dsimp only [P₁k, id_eq] at hiB
        rw [Finset.mem_singleton] at hiB
        exact Or.inr (hiB ▸ ha)
    · rintro (⟨A, hA, hiA⟩ | ha)
      · exact ⟨A, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨A, hA, rfl⟩), hiA⟩
      · exact ⟨{i}, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, ha, rfl⟩),
          Finset.mem_singleton_self i⟩
  let grp₁ : Finset ι → ℚ := fun B => ∑ i ∈ B, α i
  have hK1_L1 : ∑ B ∈ K₁, |(grp₁ B : ℝ)| ≤ 3 := by
    have hdisj_img : Disjoint (𝒫₁.image (fun A => A))
        (W1'.image (fun a => ({a} : Finset ι))) := by
      rw [Finset.disjoint_left]
      intro B hB1 hB2
      rcases Finset.mem_image.mp hB1 with ⟨A, hA, rfl⟩
      rcases Finset.mem_image.mp hB2 with ⟨a, ha, heq⟩
      have haA : a ∈ A := heq ▸ Finset.mem_singleton_self a
      exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_biUnion.mpr ⟨A, hA, haA⟩)
    have hsum_split : ∑ B ∈ K₁, |(grp₁ B : ℝ)| =
        ∑ A ∈ 𝒫₁, |∑ i ∈ A, (α i : ℝ)| + ∑ a ∈ W1', |(α a : ℝ)| := by
      dsimp only [K₁]
      rw [Finset.sum_union hdisj_img, Finset.sum_image (fun A _ B _ h => h),
        Finset.sum_image (fun a _ b _ h => Finset.singleton_injective h)]
      congr 1
      · refine Finset.sum_congr rfl fun A _ => by simp [grp₁]
      · refine Finset.sum_congr rfl fun a _ => by simp [grp₁]
    have hP1_sum_abs : ∑ A ∈ 𝒫₁, |∑ i ∈ A, (α i : ℝ)| ≤ 1 := by
      have h1 : ∑ A ∈ 𝒫₁, |∑ i ∈ A, (α i : ℝ)| ≤ ∑ A ∈ 𝒫₁, (A.card : ℝ) / (n : ℝ) :=
        Finset.sum_le_sum fun A hA => (hP1.1 A hA).2.2.2
      have h2 : (∑ A ∈ 𝒫₁, (A.card : ℝ) / (n : ℝ)) = ((𝒫₁.biUnion id).card : ℝ) / (n : ℝ) := by
        rw [Finset.card_biUnion (fun A hA B hB hne => hP1.2 hA hB hne)]
        push_cast
        simp only [id_eq, ← Finset.sum_div]
      have h3 : ((𝒫₁.biUnion id).card : ℝ) ≤ (n : ℝ) := by
        have hc : (𝒫₁.biUnion id).card ≤ S.card := Finset.card_le_card (by
          intro i hi
          rcases Finset.mem_biUnion.mp hi with ⟨A, hA, hiA⟩
          exact (hP1.1 A hA).1 hiA)
        exact_mod_cast hc.trans hSn
      have h4 : ((𝒫₁.biUnion id).card : ℝ) / (n : ℝ) ≤ (n : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_right h3 hn_r_pos.le
      have h5 : (n : ℝ) / (n : ℝ) = 1 := div_self (by positivity)
      linarith
    have hW1'_L1 : ∑ a ∈ W1', |(α a : ℝ)| ≤ |∑ A ∈ 𝒫₁, ∑ i ∈ A, (α i : ℝ)| + 1 := by
      have hq : ∑ a ∈ W1', |α a| ≤ |∑ i ∈ 𝒫₁.biUnion id, α i| + 1 := hW1_L1
      have hbi : ∑ i ∈ 𝒫₁.biUnion id, α i = ∑ A ∈ 𝒫₁, ∑ i ∈ A, α i := by
        rw [Finset.sum_biUnion (fun A hA B hB hne => hP1.2 hA hB hne)]; rfl
      rw [hbi] at hq
      have hr : ((∑ a ∈ W1', |α a| : ℚ) : ℝ) ≤
          ((|∑ A ∈ 𝒫₁, ∑ i ∈ A, α i| + 1 : ℚ) : ℝ) := by exact_mod_cast hq
      simpa using hr
    have htri : |∑ A ∈ 𝒫₁, ∑ i ∈ A, (α i : ℝ)| ≤ ∑ A ∈ 𝒫₁, |∑ i ∈ A, (α i : ℝ)| := by
      simpa using Finset.abs_sum_le_sum_abs (fun A => ∑ i ∈ A, (α i : ℝ)) 𝒫₁
    rw [hsum_split]
    linarith
  obtain ⟨T', hVT', hDT', hnbT'⟩ := depthOneTreeOn grp₁ hK1_ne
  have hnbT'_r : (T'.nodeBias grp₁ : ℝ) ≤ M₁ := by
    have h1 : (T'.nodeBias grp₁ : ℝ) ≤ ∑ B ∈ K₁, |(grp₁ B : ℝ)| := by
      have hq : (T'.nodeBias grp₁ : ℝ) ≤ ((∑ B ∈ K₁, |grp₁ B| : ℚ) : ℝ) := by
        exact_mod_cast hnbT'
      simpa using hq
    linarith
  have hsub_ex : ∀ B ∈ K₁, ∃ subB : WTree ι, subB.ValidOn (P₁k B) ∧
      subB.depth ≤ Δ - 1 ∧ (subB.nodeBias α : ℝ) ≤ M₁ := by
    intro B hB
    rcases Finset.mem_union.mp hB with hB1 | hB2
    · rcases Finset.mem_image.mp hB1 with ⟨A, hA, rfl⟩
      have hAbnd : ∀ i ∈ A, |α i| ≤ 1 := fun i hi => hbnd i ((hP1.1 A hA).1 hi)
      have hAsum : |∑ i ∈ A, α i| ≤ 1 := by
        have hA_r := (hP1.1 A hA).2.2.2
        have hA_n : (A.card : ℝ) ≤ (n : ℝ) := by
          have hc : A.card ≤ S.card := Finset.card_le_card (hP1.1 A hA).1
          exact_mod_cast hc.trans hSn
        have hlt1 : |∑ i ∈ A, (α i : ℝ)| ≤ 1 := hA_r.trans ((div_le_one (by positivity)).mpr hA_n)
        exact_mod_cast hlt1
      obtain ⟨TA, hVA, hDA, hnbA⟩ := ih1 ι α (hP1.1 A hA).2.1 (m' := A.card) le_rfl hAbnd hAsum
      have hpow : (A.card : ℝ) ^ (1 / lst22Gamma (Δ - 1)) ≤
          (2 * (n : ℝ) ^ (1 - ε)) ^ (1 / lst22Gamma (Δ - 1)) :=
        Real.rpow_le_rpow (by positivity) (hP1.1 A hA).2.2.1 (by positivity [lst22_gamma_pos (Δ - 1)])
      have hC_nn : 0 ≤ lst22RepairedC (Δ - 1) := by unfold lst22RepairedC; positivity
      exact ⟨TA, hVA, hDA, hnbA.trans (mul_le_mul_of_nonneg_left hpow hC_nn)⟩
    · rcases Finset.mem_image.mp hB2 with ⟨a, _, rfl⟩
      have hV_a : (WTree.leaf a).ValidOn (P₁k {a}) :=
        ⟨WTree.nonEmptyChildren_leaf a, by simp, by dsimp only [P₁k, id_eq]; simp⟩
      refine ⟨.leaf a, hV_a, by simp, ?_⟩
      simp only [WTree.nodeBias_leaf, Rat.cast_zero]
      linarith
  obtain ⟨i₀, _⟩ := hW1_ne
  let sub : Finset ι → WTree ι := fun B =>
    if hB : B ∈ K₁ then (hsub_ex B hB).choose else .leaf i₀
  have hVsub : ∀ B ∈ K₁, (sub B).ValidOn (P₁k B) := fun B hB => by
    dsimp only [sub]; rw [dite_eq_left hB]; exact (hsub_ex B hB).choose_spec.1
  have hDsub : ∀ B ∈ K₁, (sub B).depth ≤ Δ - 1 := fun B hB => by
    dsimp only [sub]; rw [dite_eq_left hB]; exact (hsub_ex B hB).choose_spec.2.1
  let S_img₁ : Finset ℚ := K₁.image (fun B => (sub B).nodeBias α)
  have hS_img₁_ne : S_img₁.Nonempty := Finset.image_nonempty.mpr hK1_ne
  let b₁' : ℚ := S_img₁.max' hS_img₁_ne
  have hb₁'_nn : 0 ≤ b₁' := by
    obtain ⟨B₀, hB₀⟩ := hK1_ne
    exact (WTree.nodeBias_nonneg α (sub B₀)).trans
      (Finset.le_max' S_img₁ ((sub B₀).nodeBias α) (Finset.mem_image.mpr ⟨B₀, hB₀, rfl⟩))
  have hb₁'_le : ∀ B ∈ K₁, (sub B).nodeBias α ≤ b₁' := fun B hB =>
    Finset.le_max' S_img₁ ((sub B).nodeBias α) (Finset.mem_image.mpr ⟨B, hB, rfl⟩)
  have hb₁'_real : (b₁' : ℝ) ≤ M₁ := by
    obtain ⟨B, hB, hBeq⟩ := Finset.mem_image.mp (Finset.max'_mem S_img₁ hS_img₁_ne)
    change ((S_img₁.max' hS_img₁_ne : ℚ) : ℝ) ≤ M₁
    rw [← hBeq]
    dsimp only [sub]; rw [dite_eq_left hB]
    exact (hsub_ex B hB).choose_spec.2.2
  obtain ⟨T₁, hVT1, hDT1, hnbT1⟩ := (lst22_lemma18_grouping_paste α P₁k hK1_blk_ne
    hK1_disj hK1_cov).1 (WTree.nodeBias_nonneg grp₁ T') hb₁'_nn T' hVT' hDT' le_rfl
    sub hVsub hDsub hb₁'_le
  refine ⟨T₁, hVT1, by omega, ?_⟩
  have hr : (T₁.nodeBias α : ℝ) ≤ max ((T'.nodeBias grp₁ : ℚ) : ℝ) (b₁' : ℝ) := by
    have hq : (T₁.nodeBias α : ℝ) ≤ ((max (T'.nodeBias grp₁) b₁' : ℚ) : ℝ) := by
      exact_mod_cast hnbT1
    simpa using hq
  exact (hr.trans (max_le hnbT'_r hb₁'_real)).trans hM1_ub

private theorem list_chunk_pairwise_disjoint {ι : Type} [DecidableEq ι] :
    ∀ {l : List (Finset ι)}, l.Pairwise Disjoint →
      ∀ B₁ ∈ l.toFinset, ∀ B₂ ∈ l.toFinset, B₁ ≠ B₂ → Disjoint B₁ B₂
  | [], _, B₁, hB1, _, _, _ => by simp at hB1
  | B :: l, hpw, B₁, hB1, B₂, hB2, hne => by
      have hpw' := List.pairwise_cons.mp hpw
      simp only [List.toFinset_cons, Finset.mem_insert] at hB1 hB2
      rcases hB1 with rfl | hB1' <;> rcases hB2 with rfl | hB2'
      · exact absurd rfl hne
      · exact hpw'.1 B₂ (List.mem_toFinset.mp hB2')
      · exact (hpw'.1 B₁ (List.mem_toFinset.mp hB1')).symm
      · exact list_chunk_pairwise_disjoint hpw'.2 B₁ hB1' B₂ hB2' hne

private theorem list_chunk_sum_abs_le {ι : Type} [DecidableEq ι] (α : ι → ℚ) {bnd : ℝ}
    (hbnd_nn : 0 ≤ bnd) :
    ∀ ch : List (Finset ι), ch.Pairwise Disjoint →
      (∀ B ∈ ch, |∑ i ∈ B, (α i : ℝ)| ≤ bnd) →
      |∑ i ∈ ch.toFinset.biUnion id, (α i : ℝ)| ≤ (ch.length : ℝ) * bnd
  | [], _, _ => by simp
  | B :: ch, hpw, hB_bnd => by
      have hpw' := List.pairwise_cons.mp hpw
      have hdisj : Disjoint (id B) (ch.toFinset.biUnion id) := by
        rw [Finset.disjoint_left]
        intro i hiB hich
        rcases Finset.mem_biUnion.mp hich with ⟨B', hB', hiB'⟩
        exact Finset.disjoint_left.mp (hpw'.1 B' (List.mem_toFinset.mp hB')) hiB hiB'
      rw [List.toFinset_cons, Finset.biUnion_insert, Finset.sum_union hdisj]
      dsimp only [id_eq]
      have ih := list_chunk_sum_abs_le α hbnd_nn ch hpw'.2
        fun B' hB' => hB_bnd B' (List.mem_cons_of_mem _ hB')
      have hB0 := hB_bnd B List.mem_cons_self
      have htri : |∑ i ∈ B, (α i : ℝ) + ∑ i ∈ ch.toFinset.biUnion id, (α i : ℝ)| ≤
          |∑ i ∈ B, (α i : ℝ)| + |∑ i ∈ ch.toFinset.biUnion id, (α i : ℝ)| := abs_add_le _ _
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith

private theorem list_chunk_finset_sum_abs_le {ι : Type} [DecidableEq ι] (α : ι → ℚ) {bnd : ℝ}
    (hbnd_nn : 0 ≤ bnd) :
    ∀ ch : List (Finset ι), (∀ B ∈ ch, |∑ i ∈ B, (α i : ℝ)| ≤ bnd) →
      ∑ B ∈ ch.toFinset, |∑ i ∈ B, (α i : ℝ)| ≤ (ch.length : ℝ) * bnd
  | [], _ => by simp
  | B :: ch, hB_bnd => by
      have ih := list_chunk_finset_sum_abs_le α hbnd_nn ch
        fun B' hB' => hB_bnd B' (List.mem_cons_of_mem _ hB')
      have hB0 := hB_bnd B List.mem_cons_self
      rw [List.toFinset_cons]
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      by_cases hmem : B ∈ ch.toFinset
      · rw [Finset.insert_eq_of_mem hmem]
        linarith
      · rw [Finset.sum_insert hmem]
        linarith

private theorem theorem27_phase2_chunk_tree {ι : Type} [DecidableEq ι] (α : ι → ℚ) (m : Nat)
    (M₂ bnd cap : ℝ) (hM2_ge1 : 1 ≤ M₂) (hbnd_nn : 0 ≤ bnd) (hbnd_le1 : bnd ≤ 1)
    (hC_nn : 0 ≤ lst22RepairedC m)
    (hcap_le : lst22RepairedC m * cap ^ (1 / lst22Gamma m) ≤ M₂)
    (ch : List (Finset ι)) (S_ch : Finset ι)
    (hS_ch : ∀ x, x ∈ S_ch ↔ ∃ B ∈ ch, x ∈ B)
    (hch_pw : ch.Pairwise Disjoint)
    (hch_len : (ch.length : ℝ) * bnd ≤ 1)
    (hch_mem : ∀ B ∈ ch, B.Nonempty ∧ (∀ i ∈ B, |α i| ≤ 1) ∧ (B.card : ℝ) ≤ cap ∧
      |∑ i ∈ B, (α i : ℝ)| ≤ bnd)
    (ihm_inst : ∀ {T : Finset ι}, T.Nonempty → (∀ x ∈ T, |α x| ≤ 1) → |∑ x ∈ T, α x| ≤ 1 →
      ∃ U : WTree ι, U.ValidOn T ∧ U.depth ≤ m ∧
        (U.nodeBias α : ℝ) ≤ lst22RepairedC m * (T.card : ℝ) ^ (1 / lst22Gamma m))
    (hch_ne : ch ≠ []) :
    ∃ T_ch : WTree ι, T_ch.ValidOn S_ch ∧ T_ch.depth ≤ 1 + m ∧
      (T_ch.nodeBias α : ℝ) ≤ M₂ := by
  classical
  let J : Finset (Finset ι) := ch.toFinset
  have hJ_ne : J.Nonempty := by
    obtain ⟨B0, hB0⟩ := List.exists_mem_of_ne_nil ch hch_ne
    exact ⟨B0, List.mem_toFinset.mpr hB0⟩
  have hJ_disj : ∀ B₁ ∈ J, ∀ B₂ ∈ J, B₁ ≠ B₂ → Disjoint B₁ B₂ :=
    list_chunk_pairwise_disjoint hch_pw
  have hJ_cov : J.biUnion id = S_ch := by
    ext x; simp [J, hS_ch]
  let grp_ch : Finset ι → ℚ := fun B => ∑ i ∈ B, α i
  obtain ⟨Tch_top, hVTch_top, hDTch_top, hnbTch_top⟩ := depthOneTreeOn grp_ch hJ_ne
  have hTch_top_r : (Tch_top.nodeBias grp_ch : ℝ) ≤ M₂ := by
    have h1 : (Tch_top.nodeBias grp_ch : ℝ) ≤ ∑ B ∈ J, |(grp_ch B : ℝ)| := by
      have hq : (Tch_top.nodeBias grp_ch : ℝ) ≤ ((∑ B ∈ J, |grp_ch B| : ℚ) : ℝ) := by
        exact_mod_cast hnbTch_top
      simpa [grp_ch] using hq
    have h2 : ∑ B ∈ J, |(grp_ch B : ℝ)| ≤ (ch.length : ℝ) * bnd := by
      simpa [J, grp_ch] using list_chunk_finset_sum_abs_le α hbnd_nn ch fun B hB =>
        (hch_mem B hB).2.2.2
    linarith
  have hsub_ch_ex : ∀ B : Finset ι, B ∈ J → ∃ sub_B : WTree ι,
      sub_B.ValidOn B ∧ sub_B.depth ≤ m ∧ (sub_B.nodeBias α : ℝ) ≤ M₂ := by
    intro B hBJ
    have hBch : B ∈ ch := List.mem_toFinset.mp hBJ
    obtain ⟨hBne, hBbnd, hBcap, hBsum_r⟩ := hch_mem B hBch
    have hBsum : |∑ i ∈ B, α i| ≤ 1 := by exact_mod_cast hBsum_r.trans hbnd_le1
    obtain ⟨TB, hVB, hDB, hnbB⟩ := ihm_inst hBne hBbnd hBsum
    have hpow : (B.card : ℝ) ^ (1 / lst22Gamma m) ≤ cap ^ (1 / lst22Gamma m) :=
      Real.rpow_le_rpow (by positivity) hBcap (by positivity [lst22_gamma_pos m])
    exact ⟨TB, hVB, hDB, hnbB.trans ((mul_le_mul_of_nonneg_left hpow hC_nn).trans hcap_le)⟩
  obtain ⟨B_dflt, hB_dflt⟩ := List.exists_mem_of_ne_nil ch hch_ne
  obtain ⟨i_dflt, _⟩ := (hch_mem B_dflt hB_dflt).1
  let sub_ch : Finset ι → WTree ι := fun B =>
    if hB : B ∈ J then (hsub_ch_ex B hB).choose else .leaf i_dflt
  have hVsub_ch : ∀ B ∈ J, (sub_ch B).ValidOn B := fun B hB => by
    dsimp only [sub_ch]; rw [dite_eq_left hB]; exact (hsub_ch_ex B hB).choose_spec.1
  have hDsub_ch : ∀ B ∈ J, (sub_ch B).depth ≤ m := fun B hB => by
    dsimp only [sub_ch]; rw [dite_eq_left hB]; exact (hsub_ch_ex B hB).choose_spec.2.1
  let S_img_ch : Finset ℚ := J.image (fun B => (sub_ch B).nodeBias α)
  have hS_img_ch_ne : S_img_ch.Nonempty := Finset.image_nonempty.mpr hJ_ne
  let b_ch' : ℚ := S_img_ch.max' hS_img_ch_ne
  have hb_ch'_nn : 0 ≤ b_ch' := by
    obtain ⟨B0, hB0⟩ := hJ_ne
    exact (WTree.nodeBias_nonneg α (sub_ch B0)).trans
      (Finset.le_max' S_img_ch ((sub_ch B0).nodeBias α) (Finset.mem_image.mpr ⟨B0, hB0, rfl⟩))
  have hb_ch'_le : ∀ B ∈ J, (sub_ch B).nodeBias α ≤ b_ch' := fun B hB =>
    Finset.le_max' S_img_ch ((sub_ch B).nodeBias α) (Finset.mem_image.mpr ⟨B, hB, rfl⟩)
  have hb_ch'_real : (b_ch' : ℝ) ≤ M₂ := by
    obtain ⟨B, hBJ, hBeq⟩ := Finset.mem_image.mp (Finset.max'_mem S_img_ch hS_img_ch_ne)
    change ((S_img_ch.max' hS_img_ch_ne : ℚ) : ℝ) ≤ M₂
    rw [← hBeq]
    dsimp only [sub_ch]; rw [dite_eq_left hBJ]
    exact (hsub_ch_ex B hBJ).choose_spec.2.2
  obtain ⟨T_ch, hVTch, hDTch, hnbTch⟩ := (lst22_lemma18_grouping_paste α id
    (fun B hB => (hch_mem B (List.mem_toFinset.mp hB)).1) hJ_disj hJ_cov).1
    (WTree.nodeBias_nonneg grp_ch Tch_top) hb_ch'_nn
    Tch_top hVTch_top hDTch_top le_rfl sub_ch hVsub_ch hDsub_ch hb_ch'_le
  refine ⟨T_ch, hVTch, by omega, ?_⟩
  have hr : (T_ch.nodeBias α : ℝ) ≤ max ((Tch_top.nodeBias grp_ch : ℚ) : ℝ) (b_ch' : ℝ) := by
    have hq : (T_ch.nodeBias α : ℝ) ≤ ((max (Tch_top.nodeBias grp_ch) b_ch' : ℚ) : ℝ) := by
      exact_mod_cast hnbTch
    simpa using hq
  exact hr.trans (max_le hTch_top_r hb_ch'_real)

private theorem theorem27_phase2_W2prime_card_le {ι : Type} [DecidableEq ι] (α : ι → ℚ)
    {n : Nat} (hn_pos : 0 < (n : ℝ)) {ε : ℝ} {S S₁ W₂ : Finset ι}
    (hS1_S : S₁ ⊆ S) (hW2_S1 : W₂ ⊆ S₁)
    (hsmall : (S.filter fun i => |α i| < 1 / 2).card ≤ 2)
    {𝒫₂ : Finset (Finset ι)} (hP2 : IsHigherPhase2Pack α n ε S₁ 𝒫₂)
    (hP2_card_le : (𝒫₂.card : ℝ) ≤ (n : ℝ))
    (hW2_L1 : ∑ i ∈ W₂ \ 𝒫₂.biUnion id, |α i| ≤ |∑ i ∈ 𝒫₂.biUnion id, α i| + 1) :
    ((W₂ \ 𝒫₂.biUnion id).card : ℝ) ≤ 8 * (n : ℝ) ^ ε + 4 := by
  classical
  let W2' := W₂ \ 𝒫₂.biUnion id
  have hP2_abs : ∑ B ∈ 𝒫₂, |∑ i ∈ B, (α i : ℝ)| ≤ 4 * (n : ℝ) ^ ε := by
    have h1 : ∑ B ∈ 𝒫₂, |∑ i ∈ B, (α i : ℝ)| ≤ ∑ _B ∈ 𝒫₂, 4 / (n : ℝ) ^ (1 - ε) :=
      Finset.sum_le_sum fun B hB => (hP2.1 B hB).2.2.2
    simp only [Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : (𝒫₂.card : ℝ) * (4 / (n : ℝ) ^ (1 - ε)) ≤ (n : ℝ) * (4 / (n : ℝ) ^ (1 - ε)) :=
      mul_le_mul_of_nonneg_right hP2_card_le (by positivity)
    have hrw : (n : ℝ) * (4 / (n : ℝ) ^ (1 - ε)) = 4 * (n : ℝ) ^ ε := by
      have he : (n : ℝ) ^ ε * (n : ℝ) ^ (1 - ε) = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos]; simp
      have hne1e : (n : ℝ) ^ (1 - ε) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
      field_simp; linarith
    linarith
  have hW2'_L1 : ∑ b ∈ W2', |(α b : ℝ)| ≤ 4 * (n : ℝ) ^ ε + 1 := by
    have hq : ∑ b ∈ W2', |α b| ≤ |∑ i ∈ 𝒫₂.biUnion id, α i| + 1 := hW2_L1
    have hbi : ∑ i ∈ 𝒫₂.biUnion id, α i = ∑ B ∈ 𝒫₂, ∑ i ∈ B, α i := by
      rw [Finset.sum_biUnion (fun A hA B hB hne => hP2.2 hA hB hne)]; rfl
    rw [hbi] at hq
    have hr : ((∑ b ∈ W2', |α b| : ℚ) : ℝ) ≤
        ((|∑ B ∈ 𝒫₂, ∑ i ∈ B, α i| + 1 : ℚ) : ℝ) := by exact_mod_cast hq
    have htri : |∑ B ∈ 𝒫₂, ∑ i ∈ B, (α i : ℝ)| ≤ ∑ B ∈ 𝒫₂, |∑ i ∈ B, (α i : ℝ)| := by
      simpa using Finset.abs_sum_le_sum_abs (fun B => ∑ i ∈ B, (α i : ℝ)) 𝒫₂
    have hr' : ∑ b ∈ W2', |(α b : ℝ)| ≤ |∑ B ∈ 𝒫₂, ∑ i ∈ B, (α i : ℝ)| + 1 := by
      simpa using hr
    linarith
  let W2_big := W2'.filter fun b => 1 / 2 ≤ |α b|
  let W2_sm := W2'.filter fun b => |α b| < 1 / 2
  have hdisj_bs : Disjoint W2_big W2_sm := by
    rw [Finset.disjoint_left]
    intro b hb1 hb2
    have h1 := (Finset.mem_filter.mp hb1).2
    have h2 := (Finset.mem_filter.mp hb2).2
    linarith
  have hcov_bs : W2_big ∪ W2_sm = W2' := by
    ext b; simp only [Finset.mem_union, Finset.mem_filter, W2_big, W2_sm]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hb; by_cases h : 1 / 2 ≤ |α b|
      · exact Or.inl ⟨hb, h⟩
      · exact Or.inr ⟨hb, lt_of_not_ge h⟩
  have hcard_bs : W2_big.card + W2_sm.card = W2'.card := by
    rw [← Finset.card_union_of_disjoint hdisj_bs, hcov_bs]
  have hbig_le : (W2_big.card : ℝ) * (1 / 2) ≤ 4 * (n : ℝ) ^ ε + 1 := by
    have h1_el : ∀ b ∈ W2_big, (1 / 2 : ℝ) ≤ |(α b : ℝ)| := by
      intro b hb
      have hb' : b ∈ W2'.filter (fun x => 1 / 2 ≤ |α x|) := hb
      have hbb : (1 / 2 : ℚ) ≤ |α b| := (Finset.mem_filter.mp hb').2
      have hbr : ((1 / 2 : ℚ) : ℝ) ≤ ((|α b| : ℚ) : ℝ) := by exact_mod_cast hbb
      simpa only [Rat.cast_abs, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hbr
    have h1 : (W2_big.card : ℝ) * (1 / 2) ≤ ∑ b ∈ W2_big, |(α b : ℝ)| := by
      have h := Finset.sum_le_sum h1_el
      simpa only [Finset.sum_const, nsmul_eq_mul] using h
    have h2 : ∑ b ∈ W2_big, |(α b : ℝ)| ≤ ∑ b ∈ W2', |(α b : ℝ)| :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => abs_nonneg _
    linarith
  have hsm_le : W2_sm.card ≤ 2 := by
    have hsub : W2_sm ⊆ S.filter fun i => |α i| < 1 / 2 := by
      intro b hb
      have hb1 := Finset.mem_filter.mp hb
      have hbS : b ∈ S := hS1_S (hW2_S1 (Finset.sdiff_subset hb1.1))
      exact Finset.mem_filter.mpr ⟨hbS, hb1.2⟩
    exact (Finset.card_le_card hsub).trans hsmall
  have hc_eq : (W2'.card : ℝ) = (W2_big.card : ℝ) + (W2_sm.card : ℝ) := by
    exact_mod_cast hcard_bs.symm
  have hsm_r : (W2_sm.card : ℝ) ≤ 2 := by exact_mod_cast hsm_le
  linarith

private theorem theorem27_phase2_apply_ih_and_paste {ι : Type} [DecidableEq ι] (α : ι → ℚ)
    {n m : Nat} {ε M₂ : ℝ} {chunks : List (List (Finset ι))} {W₂ W2' : Finset ι}
    (P₂k : Fin chunks.length ⊕ ι → Finset ι) (K₂ : Finset (Fin chunks.length ⊕ ι))
    (hM2_ge1 : 1 ≤ M₂)
    (hcap_le : lst22RepairedC m * (15 * (n : ℝ) ^ ε) ^ (1 / lst22Gamma m) ≤ M₂)
    (hbnd_nn : 0 ≤ 4 / (n : ℝ) ^ (1 - ε)) (hbnd_le1 : 4 / (n : ℝ) ^ (1 - ε) ≤ 1)
    (hK2_ne : K₂.Nonempty) (hK2_blk_ne : ∀ z ∈ K₂, (P₂k z).Nonempty)
    (hK2_disj : ∀ z₁ ∈ K₂, ∀ z₂ ∈ K₂, z₁ ≠ z₂ → Disjoint (P₂k z₁) (P₂k z₂))
    (hK2_cov : K₂.biUnion P₂k = W₂)
    (hK2_card_le : (K₂.card : ℝ) ≤ 15 * (n : ℝ) ^ ε)
    (hK2_mem : ∀ z ∈ K₂, (∃ k : Fin chunks.length, z = Sum.inl k) ∨ (∃ b ∈ W2', z = Sum.inr b))
    (hP2k_inl_sum : ∀ k : Fin chunks.length,
      (∑ i ∈ P₂k (Sum.inl k), (α i : ℝ)) = ∑ i ∈ chunks[k].toFinset.biUnion id, (α i : ℝ))
    (hP2k_inl_iff : ∀ k : Fin chunks.length, ∀ x, x ∈ P₂k (Sum.inl k) ↔ ∃ B ∈ chunks[k], x ∈ B)
    (hP2k_inr : ∀ b : ι, P₂k (Sum.inr b) = {b})
    (hchunks_ne : ∀ k : Fin chunks.length, chunks[k] ≠ [])
    (hchunks_pw : ∀ k : Fin chunks.length, chunks[k].Pairwise Disjoint)
    (hchunk_len_mul : ∀ ch ∈ chunks, (ch.length : ℝ) * (4 / (n : ℝ) ^ (1 - ε)) ≤ 1)
    (hchunk_B_mem : ∀ ch ∈ chunks, ∀ B ∈ ch,
      B.Nonempty ∧ (∀ i ∈ B, |α i| ≤ 1) ∧ (B.card : ℝ) ≤ 15 * (n : ℝ) ^ ε ∧
        |∑ i ∈ B, (α i : ℝ)| ≤ 4 / (n : ℝ) ^ (1 - ε))
    (hW2'_bnd : ∀ b ∈ W2', |α b| ≤ 1)
    (hW2_sum : |∑ i ∈ W₂, α i| ≤ 1) (hW2_ne : W₂.Nonempty)
    (ihm : ∀ (κ : Type) [DecidableEq κ] (β : κ → ℚ) {T : Finset κ}, T.Nonempty →
      ∀ {m' : Nat}, T.card ≤ m' → (∀ x ∈ T, |β x| ≤ 1) → |∑ x ∈ T, β x| ≤ 1 →
      ∃ U : WTree κ, U.ValidOn T ∧ U.depth ≤ m ∧
        (U.nodeBias β : ℝ) ≤ lst22RepairedC m * (m' : ℝ) ^ (1 / lst22Gamma m)) :
    ∃ T₂ : WTree ι, T₂.ValidOn W₂ ∧ T₂.depth ≤ m + (1 + m) ∧ (T₂.nodeBias α : ℝ) ≤ M₂ := by
  classical
  let grp₂ : Fin chunks.length ⊕ ι → ℚ := fun z => ∑ i ∈ P₂k z, α i
  have hgrp₂_bnd : ∀ z ∈ K₂, |grp₂ z| ≤ 1 := by
    intro z hz
    rcases hK2_mem z hz with ⟨k, rfl⟩ | ⟨b, hb, rfl⟩
    · have hch := List.getElem_mem k.isLt
      have htri_r : |(grp₂ (Sum.inl k) : ℝ)| ≤ 1 := by
        have hsum_cast : (grp₂ (Sum.inl k) : ℝ) = ∑ i ∈ chunks[k].toFinset.biUnion id, (α i : ℝ) := by
          dsimp only [grp₂]; push_cast; exact hP2k_inl_sum k
        rw [hsum_cast]
        exact (list_chunk_sum_abs_le α hbnd_nn chunks[k] (hchunks_pw k)
          (fun B hB => (hchunk_B_mem chunks[k] hch B hB).2.2.2)).trans
          (hchunk_len_mul chunks[k] hch)
      exact_mod_cast htri_r
    · simpa [grp₂, hP2k_inr b] using hW2'_bnd b hb
  have hgrp₂_sum : |∑ z ∈ K₂, grp₂ z| ≤ 1 := by
    have heq : ∑ z ∈ K₂, grp₂ z = ∑ i ∈ W₂, α i := by
      rw [← hK2_cov, Finset.sum_biUnion hK2_disj]
    rw [heq]; exact hW2_sum
  obtain ⟨T', hVT', hDT', hnbT'⟩ := ihm _ grp₂ hK2_ne (m' := K₂.card) le_rfl hgrp₂_bnd hgrp₂_sum
  have hnbT'_r : (T'.nodeBias grp₂ : ℝ) ≤ M₂ := by
    have hpow : (K₂.card : ℝ) ^ (1 / lst22Gamma m) ≤ (15 * (n : ℝ) ^ ε) ^ (1 / lst22Gamma m) :=
      Real.rpow_le_rpow (by positivity) hK2_card_le (by positivity [lst22_gamma_pos m])
    have hC_nn : 0 ≤ lst22RepairedC m := by unfold lst22RepairedC; positivity
    exact hnbT'.trans ((mul_le_mul_of_nonneg_left hpow hC_nn).trans hcap_le)
  have hsub_ex : ∀ z ∈ K₂, ∃ subz : WTree ι, subz.ValidOn (P₂k z) ∧
      subz.depth ≤ 1 + m ∧ (subz.nodeBias α : ℝ) ≤ M₂ := by
    have hC_nn : 0 ≤ lst22RepairedC m := by unfold lst22RepairedC; positivity
    have hihm_inst : ∀ {T : Finset ι}, T.Nonempty → (∀ x ∈ T, |α x| ≤ 1) → |∑ x ∈ T, α x| ≤ 1 →
        ∃ U : WTree ι, U.ValidOn T ∧ U.depth ≤ m ∧
          (U.nodeBias α : ℝ) ≤ lst22RepairedC m * (T.card : ℝ) ^ (1 / lst22Gamma m) :=
      fun hTne hTb hTs => ihm ι α hTne (m' := _) le_rfl hTb hTs
    intro z hz
    rcases hK2_mem z hz with ⟨k, rfl⟩ | ⟨b, _, rfl⟩
    · have hch := List.getElem_mem k.isLt
      exact theorem27_phase2_chunk_tree α m M₂ (4 / (n : ℝ) ^ (1 - ε)) (15 * (n : ℝ) ^ ε)
        hM2_ge1 hbnd_nn hbnd_le1 hC_nn hcap_le chunks[k] (P₂k (Sum.inl k))
        (hP2k_inl_iff k) (hchunks_pw k) (hchunk_len_mul chunks[k] hch)
        (hchunk_B_mem chunks[k] hch) hihm_inst (hchunks_ne k)
    · have hV_b : (WTree.leaf b).ValidOn (P₂k (Sum.inr b)) :=
        ⟨WTree.nonEmptyChildren_leaf b, by simp, by simp [hP2k_inr b]⟩
      refine ⟨.leaf b, hV_b, by simp, ?_⟩
      simp only [WTree.nodeBias_leaf, Rat.cast_zero]
      linarith
  obtain ⟨i₀, _⟩ := hW2_ne
  let sub : Fin chunks.length ⊕ ι → WTree ι := fun z =>
    if hz : z ∈ K₂ then (hsub_ex z hz).choose else .leaf i₀
  have hVsub : ∀ z ∈ K₂, (sub z).ValidOn (P₂k z) := fun z hz => by
    dsimp only [sub]; rw [dite_eq_left hz]; exact (hsub_ex z hz).choose_spec.1
  have hDsub : ∀ z ∈ K₂, (sub z).depth ≤ 1 + m := fun z hz => by
    dsimp only [sub]; rw [dite_eq_left hz]; exact (hsub_ex z hz).choose_spec.2.1
  let S_img₂ : Finset ℚ := K₂.image (fun z => (sub z).nodeBias α)
  have hS_img₂_ne : S_img₂.Nonempty := Finset.image_nonempty.mpr hK2_ne
  let b₂' : ℚ := S_img₂.max' hS_img₂_ne
  have hb₂'_nn : 0 ≤ b₂' := by
    obtain ⟨z₀, hz₀⟩ := hK2_ne
    exact (WTree.nodeBias_nonneg α (sub z₀)).trans
      (Finset.le_max' S_img₂ ((sub z₀).nodeBias α) (Finset.mem_image.mpr ⟨z₀, hz₀, rfl⟩))
  have hb₂'_le : ∀ z ∈ K₂, (sub z).nodeBias α ≤ b₂' := fun z hz =>
    Finset.le_max' S_img₂ ((sub z).nodeBias α) (Finset.mem_image.mpr ⟨z, hz, rfl⟩)
  have hb₂'_real : (b₂' : ℝ) ≤ M₂ := by
    obtain ⟨z, hz, hzeq⟩ := Finset.mem_image.mp (Finset.max'_mem S_img₂ hS_img₂_ne)
    change ((S_img₂.max' hS_img₂_ne : ℚ) : ℝ) ≤ M₂
    rw [← hzeq]
    dsimp only [sub]; rw [dite_eq_left hz]
    exact (hsub_ex z hz).choose_spec.2.2
  obtain ⟨T₂, hVT2, hDT2, hnbT2⟩ := (lst22_lemma18_grouping_paste α P₂k hK2_blk_ne
    hK2_disj hK2_cov).1 (WTree.nodeBias_nonneg grp₂ T') hb₂'_nn T' hVT' hDT' le_rfl
    sub hVsub hDsub hb₂'_le
  refine ⟨T₂, hVT2, by omega, ?_⟩
  have hr : (T₂.nodeBias α : ℝ) ≤ max ((T'.nodeBias grp₂ : ℚ) : ℝ) (b₂' : ℝ) := by
    have hq : (T₂.nodeBias α : ℝ) ≤ ((max (T'.nodeBias grp₂) b₂' : ℚ) : ℝ) := by
      exact_mod_cast hnbT2
    simpa using hq
  exact hr.trans (max_le hnbT'_r hb₂'_real)

private theorem theorem27_phase2_tree {ι : Type} [DecidableEq ι] (α : ι → ℚ) {Δ n : Nat}
    (hΔ_gt : 1025 ≤ Δ) (hn1 : (1 : ℝ) ≤ (n : ℝ)) {S S₁ W₂ : Finset ι}
    (hSn : S.card ≤ n) (hS1_S : S₁ ⊆ S) (hW2_S1 : W₂ ⊆ S₁)
    (hbnd : ∀ i ∈ S, |α i| ≤ 1)
    (hsmall : (S.filter fun i => |α i| < 1 / 2).card ≤ 2)
    (hd_eps : 16 ≤ (n : ℝ) ^ lst22Eps Δ)
    (hd_1eps : 20 ≤ (n : ℝ) ^ (1 - lst22Eps Δ))
    {𝒫₂ : Finset (Finset ι)} (hP2 : IsHigherPhase2Pack α n (lst22Eps Δ) S₁ 𝒫₂)
    (hW2_sub : 𝒫₂.biUnion id ⊆ W₂)
    (hW2_L1 : ∑ i ∈ W₂ \ 𝒫₂.biUnion id, |α i| ≤ |∑ i ∈ 𝒫₂.biUnion id, α i| + 1)
    (hW2_sum : |∑ i ∈ W₂, α i| ≤ 1)
    (h14 : (n : ℝ) ^ (lst22Eps Δ / lst22Gamma ((Δ - 1) / 2)) ≤
      (n : ℝ) ^ (1 / lst22Gamma Δ) / (4 * lst22Gamma Δ))
    (hCm : lst22RepairedC ((Δ - 1) / 2) * (15 : ℝ) ^ (1 / lst22Gamma ((Δ - 1) / 2)) ≤
      lst22RepairedC Δ / 8)
    (ihm : ∀ (κ : Type) [DecidableEq κ] (β : κ → ℚ) {T : Finset κ}, T.Nonempty →
      ∀ {m' : Nat}, T.card ≤ m' → (∀ x ∈ T, |β x| ≤ 1) → |∑ x ∈ T, β x| ≤ 1 →
      ∃ U : WTree κ, U.ValidOn T ∧ U.depth ≤ (Δ - 1) / 2 ∧
        (U.nodeBias β : ℝ) ≤
          lst22RepairedC ((Δ - 1) / 2) * (m' : ℝ) ^ (1 / lst22Gamma ((Δ - 1) / 2)))
    (hW2_ne : W₂.Nonempty) :
    ∃ T₂ : WTree ι, T₂.ValidOn W₂ ∧ T₂.depth ≤ Δ ∧
      (T₂.nodeBias α : ℝ) ≤ lst22RepairedC Δ * (n : ℝ) ^ (1 / lst22Gamma Δ) / (32 * lst22Gamma Δ) := by
  classical
  set Γ := lst22Gamma Δ
  set m := (Δ - 1) / 2
  set ε := lst22Eps Δ
  have hn_r_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hgam_pos : 0 < Γ := lst22_gamma_pos Δ
  have hm_ge2 : 2 ≤ m := by dsimp only [m]; omega
  let M₂ : ℝ := lst22RepairedC m * (15 * (n : ℝ) ^ ε) ^ (1 / lst22Gamma m)
  have hM2_eq : M₂ =
      lst22RepairedC m * (15 : ℝ) ^ (1 / lst22Gamma m) * (n : ℝ) ^ (ε / lst22Gamma m) := by
    dsimp only [M₂]
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hn_r_pos.le _), ← Real.rpow_mul hn_r_pos.le]
    ring_nf
  have hM2_ge1 : 1 ≤ M₂ := by
    have hC_ge8 : 8 ≤ lst22RepairedC m := lst22_repairedC_ge_eight hm_ge2
    have h15r : 1 ≤ (15 : ℝ) ^ (1 / lst22Gamma m) :=
      Real.one_le_rpow (by norm_num) (by positivity [lst22_gamma_pos m])
    have heps_pos : 0 < ε := by
      dsimp only [ε]; unfold lst22Eps
      exact div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < Δ)))
        (by positivity [Real.log_pos (by norm_num : (1 : ℝ) < 2)])
    have hneps_r : 1 ≤ (n : ℝ) ^ (ε / lst22Gamma m) :=
      Real.one_le_rpow hn1 (div_nonneg heps_pos.le (lst22_gamma_pos m).le)
    have hc15 : 8 ≤ lst22RepairedC m * (15 : ℝ) ^ (1 / lst22Gamma m) := by nlinarith
    rw [hM2_eq]
    nlinarith
  have hM2_ub : M₂ ≤ lst22RepairedC Δ * (n : ℝ) ^ (1 / Γ) / (32 * Γ) := by
    rw [hM2_eq]
    have hmul := mul_le_mul hCm h14 (Real.rpow_nonneg hn_r_pos.le _)
      (by unfold lst22RepairedC; positivity)
    exact hmul.trans_eq (by ring)
  let W2' := W₂ \ 𝒫₂.biUnion id
  obtain ⟨t_blk, ht_le_real, hreal_lt_t1⟩ := exists_nat_floor_real
    (by positivity : 0 ≤ (n : ℝ) ^ (1 - ε) / 4)
  have ht_pos : 0 < t_blk := by
    have h5 : (5 : ℝ) ≤ (n : ℝ) ^ (1 - ε) / 4 := by linarith
    have h4t : (4 : ℝ) < (t_blk : ℝ) := by linarith
    have h4n : 4 < t_blk := by exact_mod_cast h4t
    omega
  let chunks := chunkList t_blk ht_pos 𝒫₂.toList
  have hP2_list_pw : 𝒫₂.toList.Pairwise Disjoint := list_pairwise_disjoint_of_nodup 𝒫₂ hP2.2
  obtain ⟨hchunks_pw_disj, hchunks_inner_pw⟩ :=
    pairwise_chunkList_of_pairwise t_blk ht_pos hP2_list_pw
  have hchunks_mem_P2 : ∀ ch ∈ chunks, ∀ B ∈ ch, B ∈ 𝒫₂ := by
    intro ch hch B hB
    rw [← Finset.mem_toList, ← chunkList_flatten t_blk ht_pos 𝒫₂.toList]
    exact List.mem_flatten.mpr ⟨ch, hch, hB⟩
  let P₂k : Fin chunks.length ⊕ ι → Finset ι :=
    Sum.elim (fun k => chunks[k].toFinset.biUnion id) (fun b => {b})
  let K₂ : Finset (Fin chunks.length ⊕ ι) :=
    ((Finset.univ : Finset (Fin chunks.length)).image Sum.inl) ∪ (W2'.image Sum.inr)
  have hP2_cov_K : 𝒫₂.biUnion id ∪ W2' = W₂ := Finset.union_sdiff_of_subset hW2_sub
  have hK2_ne : K₂.Nonempty := by
    obtain ⟨i, hi⟩ := hW2_ne
    rw [← hP2_cov_K, Finset.mem_union] at hi
    rcases hi with hbi | hw2'
    · rcases Finset.mem_biUnion.mp hbi with ⟨B, hB, _⟩
      have hB_flat : B ∈ chunks.flatten := by
        rw [chunkList_flatten t_blk ht_pos 𝒫₂.toList]
        exact Finset.mem_toList.mpr hB
      rcases List.mem_flatten.mp hB_flat with ⟨ch, hch, _⟩
      obtain ⟨k, hk, _⟩ := List.mem_iff_getElem.mp hch
      exact ⟨Sum.inl ⟨k, hk⟩,
        Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨k, hk⟩, Finset.mem_univ _, rfl⟩)⟩
    · exact ⟨Sum.inr i, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, hw2', rfl⟩)⟩
  have hK2_blk_ne : ∀ z ∈ K₂, (P₂k z).Nonempty := fun z hz => by
    rcases Finset.mem_union.mp hz with hz1 | hz2
    · rcases Finset.mem_image.mp hz1 with ⟨k, _, rfl⟩
      have hch := List.getElem_mem k.isLt
      have hne_ch := (chunkList_spec t_blk ht_pos 𝒫₂.toList chunks[k] hch).1
      have hlen : 0 < chunks[k].length := List.length_pos_of_ne_nil hne_ch
      let B0 := chunks[k][0]
      have hB0_mem : B0 ∈ chunks[k] := List.getElem_mem hlen
      have hB0_P2 : B0 ∈ 𝒫₂ := hchunks_mem_P2 chunks[k] hch B0 hB0_mem
      obtain ⟨i0, hi0⟩ := (hP2.1 B0 hB0_P2).2.1
      exact ⟨i0, Finset.mem_biUnion.mpr ⟨B0, List.mem_toFinset.mpr hB0_mem, hi0⟩⟩
    · rcases Finset.mem_image.mp hz2 with ⟨b, _, rfl⟩
      exact Finset.singleton_nonempty b
  have hK2_disj : ∀ z₁ ∈ K₂, ∀ z₂ ∈ K₂, z₁ ≠ z₂ → Disjoint (P₂k z₁) (P₂k z₂) := by
    intro z₁ hz1 z₂ hz2 hne
    rcases Finset.mem_union.mp hz1 with h1a | h1b <;>
      rcases Finset.mem_union.mp hz2 with h2a | h2b
    · rcases Finset.mem_image.mp h1a with ⟨k₁, _, rfl⟩
      rcases Finset.mem_image.mp h2a with ⟨k₂, _, rfl⟩
      have hk_ne : k₁.val ≠ k₂.val := fun h => hne (by congr 1; exact Fin.ext h)
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      rcases Finset.mem_biUnion.mp hi1 with ⟨B₁, hB1, hiB1⟩
      rcases Finset.mem_biUnion.mp hi2 with ⟨B₂, hB2, hiB2⟩
      have hB1c : B₁ ∈ chunks[k₁] := List.mem_toFinset.mp hB1
      have hB2c : B₂ ∈ chunks[k₂] := List.mem_toFinset.mp hB2
      have hdisj_B : Disjoint B₁ B₂ := by
        rcases lt_or_gt_of_ne hk_ne with hlt | hlt
        · exact List.pairwise_iff_getElem.mp hchunks_pw_disj
            k₁.val k₂.val k₁.isLt k₂.isLt hlt B₁ hB1c B₂ hB2c
        · exact (List.pairwise_iff_getElem.mp hchunks_pw_disj
            k₂.val k₁.val k₂.isLt k₁.isLt hlt B₂ hB2c B₁ hB1c).symm
      exact Finset.disjoint_left.mp hdisj_B hiB1 hiB2
    · rcases Finset.mem_image.mp h1a with ⟨k, _, rfl⟩
      rcases Finset.mem_image.mp h2b with ⟨b, hb, rfl⟩
      dsimp only [P₂k, Sum.elim_inl, Sum.elim_inr]
      rw [Finset.disjoint_singleton_right]
      intro hi
      rcases Finset.mem_biUnion.mp hi with ⟨B, hBc, hbB⟩
      have hBP2 : B ∈ 𝒫₂ :=
        hchunks_mem_P2 chunks[k] (List.getElem_mem k.isLt) B (List.mem_toFinset.mp hBc)
      exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_biUnion.mpr ⟨B, hBP2, hbB⟩)
    · rcases Finset.mem_image.mp h1b with ⟨b, hb, rfl⟩
      rcases Finset.mem_image.mp h2a with ⟨k, _, rfl⟩
      dsimp only [P₂k, Sum.elim_inl, Sum.elim_inr]
      rw [Finset.disjoint_singleton_left]
      intro hi
      rcases Finset.mem_biUnion.mp hi with ⟨B, hBc, hbB⟩
      have hBP2 : B ∈ 𝒫₂ :=
        hchunks_mem_P2 chunks[k] (List.getElem_mem k.isLt) B (List.mem_toFinset.mp hBc)
      exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_biUnion.mpr ⟨B, hBP2, hbB⟩)
    · rcases Finset.mem_image.mp h1b with ⟨b₁, _, rfl⟩
      rcases Finset.mem_image.mp h2b with ⟨b₂, _, rfl⟩
      dsimp only [P₂k, Sum.elim_inr]
      exact Finset.disjoint_singleton.mpr fun h => hne (by subst h; rfl)
  have hK2_cov : K₂.biUnion P₂k = W₂ := by
    rw [← hP2_cov_K]
    ext i
    rw [Finset.mem_biUnion, Finset.mem_union, Finset.mem_biUnion]
    constructor
    · rintro ⟨z, hz, hiz⟩
      rcases Finset.mem_union.mp hz with hz1 | hz2
      · rcases Finset.mem_image.mp hz1 with ⟨k, _, rfl⟩
        rcases Finset.mem_biUnion.mp hiz with ⟨B, hBc, hiB⟩
        have hBP2 : B ∈ 𝒫₂ :=
          hchunks_mem_P2 chunks[k] (List.getElem_mem k.isLt) B (List.mem_toFinset.mp hBc)
        exact Or.inl ⟨B, hBP2, hiB⟩
      · rcases Finset.mem_image.mp hz2 with ⟨b, hb, rfl⟩
        simp only [P₂k, Sum.elim_inr, Finset.mem_singleton] at hiz
        exact Or.inr (hiz ▸ hb)
    · rintro (⟨B, hBP2, hiB⟩ | hiW2')
      · have hB_flat : B ∈ chunks.flatten := by
          rw [chunkList_flatten t_blk ht_pos 𝒫₂.toList]
          exact Finset.mem_toList.mpr hBP2
        rcases List.mem_flatten.mp hB_flat with ⟨ch, hch, hBch⟩
        obtain ⟨k, hk, hch_eq⟩ := List.mem_iff_getElem.mp hch
        refine ⟨Sum.inl ⟨k, hk⟩,
          Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨k, hk⟩, Finset.mem_univ _, rfl⟩),
          Finset.mem_biUnion.mpr ⟨B, List.mem_toFinset.mpr (hch_eq.symm ▸ hBch), hiB⟩⟩
      · exact ⟨Sum.inr i, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, hiW2', rfl⟩),
          by simp [P₂k]⟩
  have hK2_card_le : (K₂.card : ℝ) ≤ 15 * (n : ℝ) ^ ε := by
    have hcard_eq : K₂.card = chunks.length + W2'.card := by
      have hdisj_LR : Disjoint ((Finset.univ : Finset (Fin chunks.length)).image Sum.inl)
          (W2'.image Sum.inr) := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        rcases Finset.mem_image.mp hz1 with ⟨k, _, rfl⟩
        rcases Finset.mem_image.mp hz2 with ⟨b, _, h⟩
        cases h
      rw [Finset.card_union_of_disjoint hdisj_LR,
        Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
    have hP2_card_le : (𝒫₂.card : ℝ) ≤ (n : ℝ) := by
      have h1 : 𝒫₂.card ≤ (𝒫₂.biUnion id).card := by
        rw [Finset.card_biUnion (fun A hA B hB hne => hP2.2 hA hB hne)]
        have hle := Finset.sum_le_sum fun B (hB : B ∈ 𝒫₂) =>
          Nat.succ_le_of_lt (Finset.card_pos.mpr (hP2.1 B hB).2.1)
        simpa using hle
      have h2 : (𝒫₂.biUnion id).card ≤ S₁.card := Finset.card_le_card (by
        intro i hi
        rcases Finset.mem_biUnion.mp hi with ⟨B, hB, hiB⟩
        exact (hP2.1 B hB).1 hiB)
      have h3 : S₁.card ≤ S.card := Finset.card_le_card hS1_S
      exact_mod_cast h1.trans (h2.trans (h3.trans hSn))
    have hchunks_le : (chunks.length : ℝ) ≤ 5 * (n : ℝ) ^ ε + 1 := by
      have hmul_nat := chunkList_length_mul_le t_blk ht_pos 𝒫₂.toList
      have hlen_P2 : 𝒫₂.toList.length = 𝒫₂.card := Finset.length_toList 𝒫₂
      rw [hlen_P2] at hmul_nat
      have hmul_r : (chunks.length : ℝ) * (t_blk : ℝ) ≤ (𝒫₂.card : ℝ) + (t_blk : ℝ) := by
        exact_mod_cast hmul_nat
      have ht_r_pos : (0 : ℝ) < (t_blk : ℝ) := by exact_mod_cast ht_pos
      have hdiv : (chunks.length : ℝ) ≤ (𝒫₂.card : ℝ) / (t_blk : ℝ) + 1 := by
        rw [← div_self ht_r_pos.ne', ← add_div, le_div_iff₀ ht_r_pos]
        exact hmul_r
      have ht_lo : (n : ℝ) ^ (1 - ε) / 5 ≤ (t_blk : ℝ) := by linarith
      have hdiv2 : (𝒫₂.card : ℝ) / (t_blk : ℝ) ≤ (n : ℝ) / ((n : ℝ) ^ (1 - ε) / 5) :=
        div_le_div₀ (by positivity) hP2_card_le (by positivity) ht_lo
      have hn_eq : (n : ℝ) / ((n : ℝ) ^ (1 - ε) / 5) = 5 * (n : ℝ) ^ ε := by
        have hrw : (n : ℝ) ^ ε * (n : ℝ) ^ (1 - ε) = (n : ℝ) := by
          rw [← Real.rpow_add (by positivity)]; simp
        have hpos1e : (0 : ℝ) < (n : ℝ) ^ (1 - ε) := by positivity
        field_simp; linarith
      linarith
    have hW2'_le : (W2'.card : ℝ) ≤ 8 * (n : ℝ) ^ ε + 4 :=
      theorem27_phase2_W2prime_card_le α hn_r_pos hS1_S hW2_S1 hsmall hP2 hP2_card_le hW2_L1
    rw [hcard_eq, Nat.cast_add]
    have h16e : (16 : ℝ) ≤ (n : ℝ) ^ ε := hd_eps
    linarith
  have hbnd_nn : 0 ≤ 4 / (n : ℝ) ^ (1 - ε) := by positivity
  have hbnd_le1 : 4 / (n : ℝ) ^ (1 - ε) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hchunk_len_mul : ∀ ch ∈ chunks, (ch.length : ℝ) * (4 / (n : ℝ) ^ (1 - ε)) ≤ 1 := fun ch hch => by
    have hlen_le : (ch.length : ℝ) ≤ (t_blk : ℝ) := by
      exact_mod_cast (chunkList_spec t_blk ht_pos 𝒫₂.toList ch hch).2
    have hmul1 : (ch.length : ℝ) * (4 / (n : ℝ) ^ (1 - ε)) ≤
        (n : ℝ) ^ (1 - ε) / 4 * (4 / (n : ℝ) ^ (1 - ε)) :=
      mul_le_mul_of_nonneg_right (hlen_le.trans ht_le_real) (by positivity)
    have hne1e : (n : ℝ) ^ (1 - ε) ≠ 0 := by positivity
    have hmul2 : (n : ℝ) ^ (1 - ε) / 4 * (4 / (n : ℝ) ^ (1 - ε)) = 1 := by field_simp
    linarith
  have hchunk_B_mem : ∀ ch ∈ chunks, ∀ B ∈ ch,
      B.Nonempty ∧ (∀ i ∈ B, |α i| ≤ 1) ∧ (B.card : ℝ) ≤ 15 * (n : ℝ) ^ ε ∧
        |∑ i ∈ B, (α i : ℝ)| ≤ 4 / (n : ℝ) ^ (1 - ε) := by
    intro ch hch B hB
    have hBP2 := hchunks_mem_P2 ch hch B hB
    have h4 := (hP2.1 B hBP2).2.2.1
    have hnn : 0 ≤ (n : ℝ) ^ ε := Real.rpow_nonneg hn_r_pos.le _
    exact ⟨(hP2.1 B hBP2).2.1, fun i hi => hbnd i (hS1_S ((hP2.1 B hBP2).1 hi)),
      by linarith only [h4, hnn], (hP2.1 B hBP2).2.2.2⟩
  obtain ⟨T₂, hVT2, hDT2, hnbT2⟩ := theorem27_phase2_apply_ih_and_paste α (n := n) (m := m)
    (ε := ε) (M₂ := M₂) P₂k K₂ hM2_ge1 le_rfl hbnd_nn hbnd_le1 hK2_ne hK2_blk_ne hK2_disj
    hK2_cov hK2_card_le
    (fun z hz => by
      rcases Finset.mem_union.mp hz with hz1 | hz2
      · rcases Finset.mem_image.mp hz1 with ⟨k, _, rfl⟩; exact Or.inl ⟨k, rfl⟩
      · rcases Finset.mem_image.mp hz2 with ⟨b, hb, rfl⟩; exact Or.inr ⟨b, hb, rfl⟩)
    (fun _ => rfl)
    (fun k x => by dsimp only [P₂k, Sum.elim_inl]; simp)
    (fun b => rfl)
    (fun k => (chunkList_spec t_blk ht_pos 𝒫₂.toList chunks[k] (List.getElem_mem k.isLt)).1)
    (fun k => hchunks_inner_pw chunks[k] (List.getElem_mem k.isLt))
    hchunk_len_mul hchunk_B_mem
    (fun b hb => hbnd b (hS1_S (hW2_S1 (Finset.sdiff_subset hb))))
    hW2_sum hW2_ne ihm
  exact ⟨T₂, hVT2, by dsimp only [m] at hDT2 ⊢; omega, hnbT2.trans hM2_ub⟩

private theorem theorem27_preprocessed_aux {Δ : Nat} (hΔ_gt : 1025 ≤ Δ)
    (ihΔ : ∀ m < Δ, 2 ≤ m →
      ∀ (κ : Type) [DecidableEq κ] (β : κ → ℚ) {T : Finset κ}, T.Nonempty →
        ∀ {m' : Nat}, T.card ≤ m' → (∀ x ∈ T, |β x| ≤ 1) → |∑ x ∈ T, β x| ≤ 1 →
        ∃ U : WTree κ, U.ValidOn T ∧ U.depth ≤ m ∧
          (U.nodeBias β : ℝ) ≤ lst22RepairedC m * (m' : ℝ) ^ (1 / lst22Gamma m)) :
    ∀ (n : Nat) (ι : Type) [DecidableEq ι] (α : ι → ℚ) {S : Finset ι},
      S.Nonempty → S.card ≤ n → (∀ i ∈ S, |α i| ≤ 1) → |∑ i ∈ S, α i| ≤ 1 →
      (S.filter fun i => |α i| < 1 / 2).card ≤ 2 →
      ∃ T : WTree ι, T.ValidOn S ∧ T.depth ≤ Δ ∧
        (T.nodeBias α : ℝ) ≤ lst22RepairedC Δ * (n : ℝ) ^ (1 / lst22Gamma Δ) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
      intro ι _ α S hS hSn hbnd hsum hsmall
      have hn_pos : 0 < n := lt_of_lt_of_le (Finset.card_pos.mpr hS) hSn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
      have hn_r_pos : (0 : ℝ) < (n : ℝ) := by positivity
      by_cases hbase : (n : ℝ) ≤ lst22RepairedC Δ
      · obtain ⟨T, hVT, hDT, hnb⟩ := depthOneTreeOn α hS
        refine ⟨T, hVT, hDT.trans (by omega), ?_⟩
        have hnb_r : (T.nodeBias α : ℝ) ≤ (S.card : ℝ) := by
          have h1 : T.nodeBias α ≤ ∑ _i ∈ S, (1 : ℚ) :=
            hnb.trans (Finset.sum_le_sum fun i hi => hbnd i hi)
          have h2 : (T.nodeBias α : ℝ) ≤ ((∑ _i ∈ S, (1 : ℚ) : ℚ) : ℝ) := by exact_mod_cast h1
          simpa using h2
        have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ (1 / lst22Gamma Δ) :=
          Real.one_le_rpow hn1 (by positivity [lst22_gamma_pos Δ])
        have hSn_r : (S.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hSn
        nlinarith [show 0 ≤ lst22RepairedC Δ from by unfold lst22RepairedC; positivity]
      · have hn_gt : lst22RepairedC Δ < (n : ℝ) := lt_of_not_ge hbase
        obtain ⟨hd_eps, hd_1eps, h12, h13, h14, hC1, hCm⟩ :=
          lst22_repaired_C_delta_passes_12_13_14 hΔ_gt hn_gt
        set Γ := lst22Gamma Δ
        set m := (Δ - 1) / 2
        set ε := lst22Eps Δ
        have hgam_pos : 0 < Γ := lst22_gamma_pos Δ
        have hm_ge2 : 2 ≤ m := by dsimp only [m]; omega
        have hm_lt : m < Δ := by dsimp only [m]; omega
        have hΔ1_ge2 : 2 ≤ Δ - 1 := by omega
        have hΔ1_lt : Δ - 1 < Δ := by omega
        have h400_n : 400 < n := by
          have hc400 : 400 ≤ lst22RepairedC Δ := lst22_repairedC_ge_400 hΔ_gt
          have hr : (400 : ℝ) < (n : ℝ) := lt_of_le_of_lt hc400 hn_gt
          exact_mod_cast hr
        obtain ⟨𝒫₁, hP1, hP1_max⟩ := exists_max_higher_phase1_pack α n ε S
        obtain ⟨W₁, hW1_sub, hW1_S, hW1_L1, _hW1_sum, hS1_sum⟩ :=
          lst22_lemma22_balancing α hbnd hsum (𝒫₁.biUnion id) (by
            intro i hi
            rcases Finset.mem_biUnion.mp hi with ⟨A, hA, hiA⟩
            exact (hP1.1 A hA).1 hiA)
        let S₁ := S \ W₁
        obtain ⟨𝒫₂, hP2, hP2_max⟩ := exists_max_higher_phase2_pack α n ε S₁
        have hbnd_S1 : ∀ i ∈ S₁, |α i| ≤ 1 := fun i hi => hbnd i (Finset.sdiff_subset hi)
        obtain ⟨W₂, hW2_sub, hW2_S1, hW2_L1, hW2_sum, hS2_sum⟩ :=
          lst22_lemma22_balancing α hbnd_S1 hS1_sum (𝒫₂.biUnion id) (by
            intro i hi
            rcases Finset.mem_biUnion.mp hi with ⟨B, hB, hiB⟩
            exact (hP2.1 B hB).1 hiB)
        let S₂ := S₁ \ W₂
        have hS2_card : S₂.card ≤ n / 2 :=
          lst22_lemma28_higher_depth_halving α h400_n hd_eps hd_1eps hSn hbnd hsum hsmall
            hP1 hP1_max hW1_sub hW1_S hP2 hP2_max hW2_sub hW2_S1 hS2_sum
        let B_ub : ℝ := lst22RepairedC Δ * (n : ℝ) ^ (1 / Γ) / (32 * Γ)
        have hT1_ex : W₁.Nonempty → ∃ T₁ : WTree ι, T₁.ValidOn W₁ ∧ T₁.depth ≤ Δ ∧
            (T₁.nodeBias α : ℝ) ≤ B_ub :=
          theorem27_phase1_tree α hΔ_gt hn1 hSn hbnd hP1 hW1_sub hW1_S hW1_L1 h13 hC1
            (fun κ _ β _ hT _ hm' hbb hbs => ihΔ (Δ - 1) hΔ1_lt hΔ1_ge2 κ β hT hm' hbb hbs)
        have hT2_ex : W₂.Nonempty → ∃ T₂ : WTree ι, T₂.ValidOn W₂ ∧ T₂.depth ≤ Δ ∧
            (T₂.nodeBias α : ℝ) ≤ B_ub :=
          theorem27_phase2_tree α hΔ_gt hn1 hSn Finset.sdiff_subset hW2_S1 hbnd hsmall
            hd_eps hd_1eps hP2 hW2_sub hW2_L1 hW2_sum h14 hCm
            (fun κ _ β _ hT _ hm' hbb hbs => ihΔ m hm_lt hm_ge2 κ β hT hm' hbb hbs)
        have hT3_ex : S₂.Nonempty → ∃ T₃ : WTree ι, T₃.ValidOn S₂ ∧ T₃.depth ≤ Δ ∧
            (T₃.nodeBias α : ℝ) ≤ lst22RepairedC Δ * ((n / 2 : Nat) : ℝ) ^ (1 / Γ) := by
          intro hS2_ne
          have hS2_lt : n / 2 < n := by omega
          have hS2_S : S₂ ⊆ S := Finset.sdiff_subset.trans Finset.sdiff_subset
          exact ihn (n / 2) hS2_lt ι α hS2_ne hS2_card (fun i hi => hbnd i (hS2_S hi))
            hS2_sum ((Finset.card_le_card (Finset.filter_subset_filter _ hS2_S)).trans hsmall)
        let P₃ : Fin 3 → Finset ι := fun j =>
          if j = 0 then W₁ else if j = 1 then W₂ else S₂
        let K₃ : Finset (Fin 3) :=
          (Finset.univ : Finset (Fin 3)).filter fun j => (P₃ j).Nonempty
        have hK3_cov : K₃.biUnion P₃ = S := by
          ext i
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, K₃, P₃]
          constructor
          · rintro ⟨j, ⟨_, hij⟩⟩
            fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte,
              Fin.mk_one, Fin.reduceFinMk] at hij
            · exact hW1_S hij
            · exact Finset.sdiff_subset (hW2_S1 hij)
            · exact Finset.sdiff_subset (Finset.sdiff_subset hij)
          · intro hiS
            by_cases hi1 : i ∈ W₁
            · exact ⟨0, ⟨i, hi1⟩, by simpa using hi1⟩
            · have hiS1 : i ∈ S₁ := Finset.mem_sdiff.mpr ⟨hiS, hi1⟩
              by_cases hi2 : i ∈ W₂
              · exact ⟨1, ⟨i, hi2⟩, by simpa using hi2⟩
              · have hiS2 : i ∈ S₂ := Finset.mem_sdiff.mpr ⟨hiS1, hi2⟩
                exact ⟨2, ⟨i, hiS2⟩, by simpa using hiS2⟩
        have hK3_ne : K₃.Nonempty := by
          obtain ⟨i, hi⟩ := hS
          rw [← hK3_cov, Finset.mem_biUnion] at hi
          exact ⟨hi.choose, hi.choose_spec.1⟩
        have hK3_disj : ∀ j₁ ∈ K₃, ∀ j₂ ∈ K₃, j₁ ≠ j₂ → Disjoint (P₃ j₁) (P₃ j₂) := by
          intro j₁ _ j₂ _ hne
          fin_cases j₁ <;> fin_cases j₂ <;> simp at hne ⊢
          all_goals dsimp only [P₃]; simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one,
            Fin.reduceFinMk, ↓reduceIte]
          · exact Finset.disjoint_left.mpr fun i hi1 hi2 =>
              (Finset.mem_sdiff.mp (hW2_S1 hi2)).2 hi1
          · exact Finset.disjoint_left.mpr fun i hi1 hi2 =>
              (Finset.mem_sdiff.mp (Finset.sdiff_subset hi2)).2 hi1
          · exact Finset.disjoint_left.mpr fun i hi2 hi1 =>
              (Finset.mem_sdiff.mp (hW2_S1 hi2)).2 hi1
          · exact Finset.disjoint_left.mpr fun i hi2 hi3 =>
              (Finset.mem_sdiff.mp hi3).2 hi2
          · exact Finset.disjoint_left.mpr fun i hi3 hi1 =>
              (Finset.mem_sdiff.mp (Finset.sdiff_subset hi3)).2 hi1
          · exact Finset.disjoint_left.mpr fun i hi3 hi2 =>
              (Finset.mem_sdiff.mp hi3).2 hi2
        have hsub3_ex : ∀ j ∈ K₃, ∃ Tj : WTree ι, Tj.ValidOn (P₃ j) ∧ Tj.depth ≤ Δ ∧
            (Tj.nodeBias α : ℝ) ≤ (if j = 0 then B_ub
              else if j = 1 then B_ub
              else lst22RepairedC Δ * ((n / 2 : Nat) : ℝ) ^ (1 / Γ)) := by
          intro j hj
          have hne := (Finset.mem_filter.mp hj).2
          fin_cases j
          · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, P₃] at hne ⊢; exact hT1_ex hne
          · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, P₃] at hne ⊢
            exact hT2_ex hne
          · simp only [Fin.reduceFinMk, Fin.isValue, ↓reduceIte, P₃] at hne ⊢; exact hT3_ex hne
        obtain ⟨i₀, _⟩ := hS
        let sub₃ : Fin 3 → WTree ι := fun j =>
          if hj : j ∈ K₃ then (hsub3_ex j hj).choose else .leaf i₀
        let b₃_fun : Fin 3 → ℚ := fun j =>
          if hj : j ∈ K₃ then max ((sub₃ j).nodeBias α) 1 else 0
        have hb₃_nn : ∀ j ∈ K₃, 0 ≤ b₃_fun j := fun j hj => by
          dsimp only [b₃_fun]; rw [dite_eq_left hj]; exact le_max_of_le_right zero_le_one
        have hVsub₃ : ∀ j ∈ K₃, (sub₃ j).ValidOn (P₃ j) := fun j hj => by
          dsimp only [sub₃]; rw [dite_eq_left hj]; exact (hsub3_ex j hj).choose_spec.1
        have hDsub₃ : ∀ j ∈ K₃, (sub₃ j).depth ≤ Δ := fun j hj => by
          dsimp only [sub₃]; rw [dite_eq_left hj]; exact (hsub3_ex j hj).choose_spec.2.1
        have hnbsub₃ : ∀ j ∈ K₃, (sub₃ j).nodeBias α ≤ b₃_fun j := fun j hj => by
          dsimp only [b₃_fun]; rw [dite_eq_left hj]; exact le_max_left _ _
        have hrootsub₃ : ∀ j ∈ K₃,
            (match sub₃ j with
              | .leaf i => |α i|
              | .node cs => (cs.map (fun c => |c.sumVal α|)).sum) ≤ b₃_fun j := by
          intro j hj
          have hPj_S : P₃ j ⊆ S := fun i hi => by
            rw [← hK3_cov]; exact Finset.mem_biUnion.mpr ⟨j, hj, hi⟩
          cases hsk : sub₃ j with
          | leaf i =>
              have hV := hVsub₃ j hj
              rw [hsk] at hV
              have hiS : i ∈ S := hPj_S (hV.2.2 ▸ (by simp [WTree.leafList_leaf]))
              dsimp only [b₃_fun]; rw [dite_eq_left hj]
              exact (hbnd i hiS).trans (le_max_right _ _)
          | node cs =>
              have hnb_le : (cs.map (fun c => |c.sumVal α|)).sum ≤ (sub₃ j).nodeBias α := by
                rw [hsk, WTree.nodeBias_node]; exact le_max_left _ _
              exact hnb_le.trans (hnbsub₃ j hj)
        obtain ⟨T, hVT, hDT, hnbT⟩ := lst22_lemma21_pasting α hK3_ne P₃ hK3_disj hK3_cov
          (by omega : 1 ≤ Δ) sub₃ b₃_fun b₃_fun hb₃_nn hb₃_nn hVsub₃ hDsub₃ hnbsub₃ hrootsub₃
        have hsum_b₃ : (∑ j ∈ K₃, b₃_fun j : ℝ) ≤ lst22RepairedC Δ * (n : ℝ) ^ (1 / Γ) := by
          have hnr_pos : 0 < (n : ℝ) ^ (1 / Γ) := Real.rpow_pos_of_pos (by positivity) _
          have hnr_ge1 : 1 ≤ (n : ℝ) ^ (1 / Γ) := Real.one_le_rpow hn1 (by positivity)
          have hC_pos : 0 < lst22RepairedC Δ := by unfold lst22RepairedC; positivity
          have h3_le_slack : (3 : ℝ) ≤ lst22RepairedC Δ * (n : ℝ) ^ (1 / Γ) / (4 * Γ) := by
            have h16 := lst22_gamma_16_le_repairedC hΔ_gt
            have hdiv16 : 4 ≤ lst22RepairedC Δ / (4 * Γ) := by
              rw [le_div_iff₀ (by positivity)]; linarith
            have hmul : 4 * (1 : ℝ) ≤ lst22RepairedC Δ / (4 * Γ) * (n : ℝ) ^ (1 / Γ) :=
              mul_le_mul hdiv16 hnr_ge1 (by norm_num) (by positivity)
            calc (3 : ℝ) ≤ 4 * 1 := by norm_num
              _ ≤ lst22RepairedC Δ / (4 * Γ) * (n : ℝ) ^ (1 / Γ) := hmul
              _ = lst22RepairedC Δ * (n : ℝ) ^ (1 / Γ) / (4 * Γ) := by ring
          have hle_split : ∑ j ∈ K₃, (b₃_fun j : ℝ) ≤
              ((if (0 : Fin 3) ∈ K₃ then B_ub + 1 else 0) +
               (if (1 : Fin 3) ∈ K₃ then B_ub + 1 else 0) +
               (if (2 : Fin 3) ∈ K₃ then
                 lst22RepairedC Δ * ((n / 2 : Nat) : ℝ) ^ (1 / Γ) + 1 else 0)) := by
            have h012 : ∀ j ∈ K₃, (b₃_fun j : ℝ) ≤
                (if j = 0 then B_ub + 1
                  else if j = 1 then B_ub + 1
                  else lst22RepairedC Δ * ((n / 2 : Nat) : ℝ) ^ (1 / Γ) + 1) := by
              intro j hj
              dsimp only [b₃_fun]; rw [dite_eq_left hj]
              have hnb_r : (((sub₃ j).nodeBias α : ℚ) : ℝ) ≤
                  (if j = 0 then B_ub
                    else if j = 1 then B_ub
                    else lst22RepairedC Δ * ((n / 2 : Nat) : ℝ) ^ (1 / Γ)) := by
                dsimp only [sub₃]; rw [dite_eq_left hj]; exact (hsub3_ex j hj).choose_spec.2.2
              have hmax_r : ((max ((sub₃ j).nodeBias α) 1 : ℚ) : ℝ) =
                  max (((sub₃ j).nodeBias α : ℚ) : ℝ) 1 := by simp
              have hnn_n2 : 0 ≤ ((n / 2 : Nat) : ℝ) ^ (1 / Γ) := Real.rpow_nonneg (by positivity) _
              have hc2_nn : 0 ≤ lst22RepairedC Δ * ((n / 2 : Nat) : ℝ) ^ (1 / Γ) :=
                mul_nonneg hC_pos.le hnn_n2
              have hBub_nn : 0 ≤ B_ub := by dsimp only [B_ub]; positivity
              rw [hmax_r]
              split_ifs at hnb_r ⊢ <;> exact max_le (by linarith) (by linarith)
            have hsum_all : ∑ j ∈ K₃, (b₃_fun j : ℝ) ≤
                ∑ j ∈ (Finset.univ : Finset (Fin 3)),
                  (if j ∈ K₃ then (if j = 0 then B_ub + 1
                    else if j = 1 then B_ub + 1
                    else lst22RepairedC Δ * ((n / 2 : Nat) : ℝ) ^ (1 / Γ) + 1) else 0) := by
              rw [← Finset.sum_filter]
              have hfilt : (Finset.univ : Finset (Fin 3)).filter (fun j => j ∈ K₃) = K₃ := by
                ext j; simp
              rw [hfilt]
              exact Finset.sum_le_sum h012
            refine hsum_all.trans (le_of_eq ?_)
            have h10 : (1 : Fin 3) ≠ 0 := by decide
            have h20 : (2 : Fin 3) ≠ 0 := by decide
            have h21 : (2 : Fin 3) ≠ 1 := by decide
            rw [Fin.sum_univ_three]
            simp only [Fin.isValue, h10, h20, h21, ↓reduceIte, add_assoc]
          have hBub_nn : 0 ≤ B_ub := by dsimp only [B_ub]; positivity
          have hit0 : (if (0 : Fin 3) ∈ K₃ then B_ub + 1 else 0) ≤ B_ub + 1 := by
            split_ifs <;> linarith
          have hit1 : (if (1 : Fin 3) ∈ K₃ then B_ub + 1 else 0) ≤ B_ub + 1 := by
            split_ifs <;> linarith
          have hit2 : (if (2 : Fin 3) ∈ K₃ then
              lst22RepairedC Δ * ((n / 2 : Nat) : ℝ) ^ (1 / Γ) + 1 else 0) ≤
              lst22RepairedC Δ * ((n : ℝ) ^ (1 / Γ) * (1 - 1 / (2 * Γ))) + 1 := by
            have hmul3 : lst22RepairedC Δ * ((n / 2 : Nat) : ℝ) ^ (1 / Γ) ≤
                lst22RepairedC Δ * ((n : ℝ) ^ (1 / Γ) * (1 - 1 / (2 * Γ))) :=
              mul_le_mul_of_nonneg_left h12 hC_pos.le
            have hnn_sub : 0 ≤ lst22RepairedC Δ * ((n : ℝ) ^ (1 / Γ) * (1 - 1 / (2 * Γ))) := by
              have : 0 ≤ 1 - 1 / (2 * Γ) := by
                have : 1 ≤ Γ := lst22_gamma_ge_one Δ
                have : 1 / (2 * Γ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
                linarith
              positivity
            split_ifs <;> linarith
          have hsum_all_bounds :
              B_ub + B_ub + lst22RepairedC Δ * ((n : ℝ) ^ (1 / Γ) * (1 - 1 / (2 * Γ))) + 3 ≤
              lst22RepairedC Δ * (n : ℝ) ^ (1 / Γ) := by
            have hterm : B_ub + B_ub +
                lst22RepairedC Δ * ((n : ℝ) ^ (1 / Γ) * (1 - 1 / (2 * Γ))) +
                lst22RepairedC Δ * (n : ℝ) ^ (1 / Γ) / (4 * Γ) ≤
                lst22RepairedC Δ * (n : ℝ) ^ (1 / Γ) := by
              have heq :
                  B_ub + B_ub +
                  lst22RepairedC Δ * ((n : ℝ) ^ (1 / Γ) * (1 - 1 / (2 * Γ))) +
                  lst22RepairedC Δ * (n : ℝ) ^ (1 / Γ) / (4 * Γ) =
                  lst22RepairedC Δ * (n : ℝ) ^ (1 / Γ) * (1 - 3 / (16 * Γ)) := by
                dsimp only [B_ub]; field_simp; ring
              rw [heq]
              have hfrac_le : 1 - 3 / (16 * Γ) ≤ 1 := by
                linarith [show (0 : ℝ) ≤ 3 / (16 * Γ) from by positivity]
              nlinarith [show 0 ≤ lst22RepairedC Δ * (n : ℝ) ^ (1 / Γ) from by positivity]
            linarith
          linarith
        refine ⟨T, hVT, hDT, ?_⟩
        have hmax_le : max (∑ j ∈ K₃, b₃_fun j) (∑ j ∈ K₃, b₃_fun j) = ∑ j ∈ K₃, b₃_fun j :=
          max_self _
        rw [hmax_le] at hnbT
        have hr : (T.nodeBias α : ℝ) ≤ (∑ j ∈ K₃, b₃_fun j : ℝ) := by
          have hq : (T.nodeBias α : ℝ) ≤ ((∑ j ∈ K₃, b₃_fun j : ℚ) : ℝ) := by exact_mod_cast hnbT
          simpa using hq
        exact hr.trans hsum_b₃

private theorem theorem27_general_aux {Δ : Nat} (hΔ2 : 2 ≤ Δ) :
    ∀ {ι : Type} [DecidableEq ι] (α : ι → ℚ) {S : Finset ι}, S.Nonempty →
      ∀ {n : Nat}, S.card ≤ n → (∀ i ∈ S, |α i| ≤ 1) → |∑ i ∈ S, α i| ≤ 1 →
      ∃ T : WTree ι, T.ValidOn S ∧ T.depth ≤ Δ ∧
        (T.nodeBias α : ℝ) ≤ lst22RepairedC Δ * (n : ℝ) ^ (1 / lst22Gamma Δ) := by
  classical
  have hmain : ∀ (Δ : Nat), 2 ≤ Δ →
      ∀ (ι : Type) [DecidableEq ι] (α : ι → ℚ) {S : Finset ι}, S.Nonempty →
        ∀ {n : Nat}, S.card ≤ n → (∀ i ∈ S, |α i| ≤ 1) → |∑ i ∈ S, α i| ≤ 1 →
        ∃ T : WTree ι, T.ValidOn S ∧ T.depth ≤ Δ ∧
          (T.nodeBias α : ℝ) ≤ lst22RepairedC Δ * (n : ℝ) ^ (1 / lst22Gamma Δ) := by
    intro Δ
    induction Δ using Nat.strong_induction_on with
    | _ Δ ihΔ =>
      intro hΔ2
      by_cases hΔ_le : Δ ≤ 1024
      · intro ι _ α S hS n hSn hbnd hsum
        have hn_pos : 0 < n := lt_of_lt_of_le (Finset.card_pos.mpr hS) hSn
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
        have hn_r_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have hL1 : ∑ i ∈ S, |(α i : ℝ)| ≤ (n : ℝ) := by
          have h1 : ∑ i ∈ S, |(α i : ℝ)| ≤ ∑ _i ∈ S, (1 : ℝ) :=
            Finset.sum_le_sum fun i hi => by exact_mod_cast hbnd i hi
          have h2 : ∑ _i ∈ S, (1 : ℝ) = (S.card : ℝ) := by simp
          exact h1.trans (h2 ▸ by exact_mod_cast hSn)
        obtain ⟨T, hVT, hDT, hnb⟩ := lst22_lemma20_balanced_tree α hS (by omega : 1 ≤ Δ)
          (n : ℝ) hbnd hL1 hsum
        have hgam_le : lst22Gamma Δ ≤ (Δ : ℝ) := lst22_gamma_le_self hΔ2 hΔ_le
        have hexp_le : 1 / (Δ : ℝ) ≤ 1 / lst22Gamma Δ :=
          one_div_le_one_div_of_le (lst22_gamma_pos Δ) hgam_le
        have hrpow_le : (n : ℝ) ^ (1 / (Δ : ℝ)) ≤ (n : ℝ) ^ (1 / lst22Gamma Δ) :=
          Real.rpow_le_rpow_of_exponent_le hn1 hexp_le
        have hC_ge8 : 8 ≤ lst22RepairedC Δ := lst22_repairedC_ge_eight hΔ2
        have hnn_rpow : 0 ≤ (n : ℝ) ^ (1 / (Δ : ℝ)) := Real.rpow_nonneg hn_r_pos.le _
        have hrhs : 5 * (n : ℝ) ^ (1 / (Δ : ℝ)) ≤
            lst22RepairedC Δ * (n : ℝ) ^ (1 / lst22Gamma Δ) := by
          nlinarith
        exact ⟨T, hVT, hDT, hnb.trans hrhs⟩
      · have hΔ_gt : 1025 ≤ Δ := by omega
        intro ι _ α S hS n hSn hbnd hsum
        obtain ⟨P, hP_blk, hP_pw, hP_cov, hP_small, hP_lift⟩ :=
          lst22_lemma19_preprocessing α hbnd
        have hP_ne_len : 0 < P.length := by
          by_contra h0
          have hP0 : P = [] := List.length_eq_zero_iff.mp (by omega)
          rw [hP0, List.foldr_nil] at hP_cov
          obtain ⟨i, hi⟩ := hS
          rw [← hP_cov] at hi
          cases hi
        let grp : Fin P.length → ℚ := fun k => ∑ i ∈ P[k], α i
        have hmem_sub : ∀ {L : List (Finset ι)} {B : Finset ι},
            B ∈ L → B ⊆ L.foldr (· ∪ ·) ∅ := fun {L B} hB i hi => by
          induction L with
          | nil => cases hB
          | cons a l ih =>
              simp only [List.foldr_cons, Finset.mem_union]
              rcases List.mem_cons.mp hB with rfl | hB
              · exact Or.inl hi
              · exact Or.inr (ih hB)
        have hP_sum_eq : ∑ k : Fin P.length, grp k = ∑ i ∈ S, α i := by
          have hdisj : ∀ k₁ ∈ (Finset.univ : Finset (Fin P.length)),
              ∀ k₂ ∈ (Finset.univ : Finset (Fin P.length)), k₁ ≠ k₂ → Disjoint P[k₁] P[k₂] := by
            intro k₁ _ k₂ _ hne
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
            · exact List.pairwise_iff_getElem.mp hP_pw k₁.val k₂.val k₁.isLt k₂.isLt hlt
            · exact (List.pairwise_iff_getElem.mp hP_pw k₂.val k₁.val k₂.isLt k₁.isLt hlt).symm
          have hcov_bi : (Finset.univ : Finset (Fin P.length)).biUnion (fun k => P[k]) = S := by
            have hex_sub : ∀ {L : List (Finset ι)} {i : ι},
                i ∈ L.foldr (· ∪ ·) ∅ → ∃ B ∈ L, i ∈ B := fun {L i} hi => by
              induction L with
              | nil => simp at hi
              | cons a l ih =>
                  simp only [List.foldr_cons, Finset.mem_union] at hi
                  rcases hi with ha | hl
                  · exact ⟨a, List.mem_cons_self, ha⟩
                  · obtain ⟨B, hB, hiB⟩ := ih hl
                    exact ⟨B, List.mem_cons_of_mem a hB, hiB⟩
            ext i
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨k, hk⟩
              exact hP_cov ▸ hmem_sub (List.getElem_mem k.isLt) hk
            · intro hiS
              obtain ⟨B, hB, hiB⟩ := hex_sub (hP_cov.symm ▸ hiS)
              obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hB
              exact ⟨⟨k, hk⟩, hiB⟩
          rw [← hcov_bi, Finset.sum_biUnion hdisj]
        by_cases hP1 : P.length = 1
        · obtain ⟨B₀, hB₀⟩ := List.length_eq_one_iff.mp hP1
          have hB₀_mem : B₀ ∈ P := by rw [hB₀]; exact List.mem_cons_self
          have hB₀_eq : B₀ = S := by simpa [hB₀] using hP_cov
          obtain ⟨T, hVT, hDT, hnb⟩ := depthOneTreeOn α hS
          have hmono := (hP_blk B₀ hB₀_mem).2.1
          have hL1_le1 : ∑ i ∈ S, |α i| ≤ 1 := by
            rw [← hB₀_eq]
            rcases hmono with hpos | hneg
            · have h1 : ∀ i ∈ B₀, |α i| = α i := fun i hi => abs_of_nonneg (hpos i hi)
              rw [Finset.sum_congr rfl h1, ← abs_of_nonneg (Finset.sum_nonneg hpos), hB₀_eq]
              exact hsum
            · have h1 : ∀ i ∈ B₀, |α i| = -α i := fun i hi => abs_of_nonpos (hneg i hi)
              rw [Finset.sum_congr rfl h1, Finset.sum_neg_distrib,
                ← abs_of_nonpos (Finset.sum_nonpos hneg), hB₀_eq]
              exact hsum
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast lt_of_lt_of_le (Finset.card_pos.mpr hS) hSn
          have h1_rpow : (1 : ℝ) ≤ (n : ℝ) ^ (1 / lst22Gamma Δ) :=
            Real.one_le_rpow hn1 (by positivity [lst22_gamma_pos Δ])
          have hC_ge1 : 1 ≤ lst22RepairedC Δ := by
            unfold lst22RepairedC
            have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((Δ : ℝ) * (Nat.clog 2 Δ : ℝ) * lst22Gamma Δ) :=
              Real.one_le_rpow (by norm_num) (by positivity [lst22_gamma_pos Δ])
            linarith
          have hnb_r : (T.nodeBias α : ℝ) ≤ lst22RepairedC Δ * (n : ℝ) ^ (1 / lst22Gamma Δ) := by
            have hq : (T.nodeBias α : ℝ) ≤ 1 := by exact_mod_cast hnb.trans hL1_le1
            nlinarith
          exact ⟨T, hVT, hDT.trans (by omega), hnb_r⟩
        · have hP2_len : 2 ≤ P.length := by omega
          have hP_le_S : P.length ≤ S.card := by
            let pick : Fin P.length → ι := fun k =>
              (hP_blk P[k] (List.getElem_mem k.isLt)).1.choose
            have hinj : Function.Injective pick := by
              intro k₁ k₂ heq
              by_contra hne
              have hdisj : Disjoint P[k₁] P[k₂] := by
                rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
                · exact List.pairwise_iff_getElem.mp hP_pw k₁.val k₂.val k₁.isLt k₂.isLt hlt
                · exact (List.pairwise_iff_getElem.mp hP_pw k₂.val k₁.val k₂.isLt k₁.isLt hlt).symm
              have h1 : pick k₁ ∈ P[k₁] := (hP_blk P[k₁] (List.getElem_mem k₁.isLt)).1.choose_spec
              have h2 : pick k₁ ∈ P[k₂] := heq ▸ (hP_blk P[k₂] (List.getElem_mem k₂.isLt)).1.choose_spec
              exact Finset.disjoint_left.mp hdisj h1 h2
            have hmem_pick : ∀ k : Fin P.length, pick k ∈ S := fun k => by
              have hsub : P[k] ⊆ P.foldr (· ∪ ·) ∅ := hmem_sub (List.getElem_mem k.isLt)
              rw [hP_cov] at hsub
              exact hsub (hP_blk P[k] (List.getElem_mem k.isLt)).1.choose_spec
            let pickSub : Fin P.length → ↥S := fun k => ⟨pick k, hmem_pick k⟩
            have hinjSub : Function.Injective pickSub := fun k₁ k₂ h =>
              hinj (congrArg Subtype.val h)
            have hcard := Fintype.card_le_of_injective pickSub hinjSub
            simpa using hcard
          have hP_le_n : P.length ≤ n := hP_le_S.trans hSn
          have hsmall_fin : (Finset.univ.filter fun k : Fin P.length => |grp k| < 1 / 2).card ≤ 2 := by
            let idxList := (List.finRange P.length).filter (fun k => decide (|grp k| < 1 / 2))
            have hmap_fr : (List.finRange P.length).map (fun k : Fin P.length => P[k]) = P := by
              apply List.ext_getElem
              · simp
              · intro i _ _; simp
            have hfilt_eq : P.filter (fun B => decide (|∑ i ∈ B, α i| < 1 / 2)) =
                idxList.map (fun k : Fin P.length => P[k]) := by
              nth_rw 1 [← hmap_fr]
              rw [List.filter_map]
              congr 1
            have hnodup_idx : idxList.Nodup := (List.nodup_finRange P.length).filter _
            have htoF : idxList.toFinset =
                Finset.univ.filter fun k : Fin P.length => |grp k| < 1 / 2 := by
              ext k; simp [idxList]
            calc (Finset.univ.filter fun k : Fin P.length => |grp k| < 1 / 2).card
                = idxList.toFinset.card := by rw [htoF]
              _ = idxList.length := List.toFinset_card_of_nodup hnodup_idx
              _ = (idxList.map (fun k : Fin P.length => P[k])).length := (List.length_map _).symm
              _ = (P.filter fun B => decide (|∑ i ∈ B, α i| < 1 / 2)).length := by rw [hfilt_eq]
              _ ≤ 2 := hP_small
          have : Nonempty (Fin P.length) := ⟨⟨0, hP_ne_len⟩⟩
          obtain ⟨T', hVT', hDT', hnbT'⟩ := theorem27_preprocessed_aux hΔ_gt ihΔ P.length
            (Fin P.length) grp Finset.univ_nonempty (by simp)
            (fun k _ => (hP_blk P[k] (List.getElem_mem k.isLt)).2.2)
            (by rw [hP_sum_eq]; exact hsum) hsmall_fin
          have hDT'_ge1 : 1 ≤ T'.depth := by
            cases hT' : T' with
            | leaf k =>
                exfalso
                have hls := hVT'.2.2
                rw [hT', WTree.leafList_leaf, List.toFinset_cons, List.toFinset_nil] at hls
                have hc := congrArg Finset.card hls
                simp at hc; omega
            | node _ => simp
          obtain ⟨T, hVT, hDT, hnbT⟩ := hP_lift T' hVT' hDT'_ge1
          have hle_n : (T.nodeBias α : ℝ) ≤ lst22RepairedC Δ * (n : ℝ) ^ (1 / lst22Gamma Δ) := by
            have hq : (T.nodeBias α : ℝ) ≤ (T'.nodeBias grp : ℝ) := by exact_mod_cast hnbT
            have hpow : (P.length : ℝ) ^ (1 / lst22Gamma Δ) ≤ (n : ℝ) ^ (1 / lst22Gamma Δ) :=
              Real.rpow_le_rpow (by positivity) (by exact_mod_cast hP_le_n)
                (by positivity [lst22_gamma_pos Δ])
            have hC_nn : 0 ≤ lst22RepairedC Δ := by unfold lst22RepairedC; positivity
            exact hq.trans (hnbT'.trans (mul_le_mul_of_nonneg_left hpow hC_nn))
          exact ⟨T, hVT, hDT.trans hDT', hle_n⟩
  exact fun {ι} _ α {S} hS {n} hSn hbnd hsum => hmain Δ hΔ2 ι α hS hSn hbnd hsum

/-- **`Theorem 27` (`Theorem 5`, `lst22_theorem27_higher_depth_barrier`, Repaired `C_Δ`):**
For every depth `Δ ≥ 2`, dimension `d ≥ 1`, and balanced weight vector `α : Fin d → ℚ`
(`∀ i, |α i| ≤ 1`, `|∑ i, α i| ≤ 1`), there exists a valid, reduced, depth-`≤ Δ` `WTree (Fin d)`
covering `Finset.univ` with `(T.nodeBias α : ℝ) ≤ lst22RepairedC Δ · d^{1 / Γ(Δ)}` (hence
`(nodeBiasDelta Δ α : ℝ) ≤ lst22RepairedC Δ · d^{1 / Γ(Δ)}`), where
`Γ(Δ) = 2^{(log₂ Δ)^2 / 10}` and `lst22RepairedC Δ = 2 · 2^{Δ · ⌈log₂ Δ⌉ · Γ(Δ)}`. -/
theorem lst22_theorem27_higher_depth_barrier {Δ d : Nat} (hΔ : 2 ≤ Δ) (hd : 1 ≤ d)
    (α : Fin d → ℚ) (hbnd : ∀ i : Fin d, |α i| ≤ 1) (hsum : |∑ i : Fin d, α i| ≤ 1) :
    ∃ T : WTree (Fin d), T.ValidOn Finset.univ ∧ T.Reduced ∧ T.depth ≤ Δ ∧
      (T.nodeBias α : ℝ) ≤ lst22RepairedC Δ * (d : ℝ) ^ (1 / lst22Gamma Δ) ∧
      (nodeBiasDelta Δ α : ℝ) ≤ lst22RepairedC Δ * (d : ℝ) ^ (1 / lst22Gamma Δ) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨T, hVT, hDT, hnb⟩ := theorem27_general_aux hΔ α
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin d)).Nonempty)
    (n := d) (by simp) (fun i _ => hbnd i) hsum
  have hVR := WTree.reduce_validOn hVT
  have hRR := WTree.reduce_reduced hVT.1
  have hDR := (WTree.reduce_depth_le T).trans hDT
  have hnbR : (T.reduce.nodeBias α : ℝ) ≤ lst22RepairedC Δ * (d : ℝ) ^ (1 / lst22Gamma Δ) :=
    (show (T.reduce.nodeBias α : ℝ) ≤ (T.nodeBias α : ℝ) from by
      exact_mod_cast WTree.reduce_nodeBias_le α T).trans hnb
  have hdelta : (nodeBiasDelta Δ α : ℝ) ≤ lst22RepairedC Δ * (d : ℝ) ^ (1 / lst22Gamma Δ) := by
    have hq : (nodeBiasDelta Δ α : ℝ) ≤ (T.reduce.nodeBias α : ℝ) := by
      exact_mod_cast nodeBiasDelta_le_of_valid hd (by omega) α hVR hRR hDR
    exact hq.trans hnbR
  exact ⟨T.reduce, hVR, hRR, hDR, hnbR, hdelta⟩

/-! ## Section 3: Physical Clocked `BinaryMachine` Witnesses (`Type 0`) -/

private theorem bmPolyTimeBool_to_bmDecidableInP {L : PNP.HeytingRefutationLattice.Word → Bool}
    (h : PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun x => [L x])) :
    PNP.HeytingFPBinaryBridge.BMDecidableInP L := by
  rcases h with ⟨w⟩
  refine ⟨⟨w.prog, w.coeff, w.deg, fun x => ?_⟩⟩
  have hspec := w.spec x
  dsimp only [PNP.HeytingFPBinaryBridge.evalTransducer,
    PNP.HeytingFPBinaryBridge.haltWordOutput, PNP.HeytingFPBinaryBridge.isHaltConfig] at hspec
  dsimp only [PNP.BinaryMachine.evaluate, PNP.BinaryMachine.haltOutput]
  cases hl : PNP.BinaryMachine.lookup w.prog
      (PNP.BinaryMachine.boundedRun w.prog (w.coeff * (x.length + 1) ^ w.deg)
        (PNP.BinaryMachine.initial x)).1.1
      (PNP.BinaryMachine.boundedRun w.prog (w.coeff * (x.length + 1) ^ w.deg)
        (PNP.BinaryMachine.initial x)).1.2.2.1 with
  | none => simp [hl] at hspec
  | some ins =>
      simp only [hl] at hspec
      by_cases h0 : ins.2 = 0
      · simp only [h0, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hspec
        dsimp only [PNP.HeytingFPBinaryBridge.tapeWord] at hspec
        cases hhd : (PNP.BinaryMachine.boundedRun w.prog (w.coeff * (x.length + 1) ^ w.deg)
            (PNP.BinaryMachine.initial x)).1.2.2.1 with
        | none => simp [hhd, PNP.HeytingFPBinaryBridge.readTapePrefix] at hspec
        | some b =>
            simp only [hhd, PNP.HeytingFPBinaryBridge.readTapePrefix, List.cons.injEq] at hspec
            simp [h0, hspec.1]
      · simp [h0] at hspec

/-- Canonical `Type 0` balanced-pair language on self-delimiting binary words: accepts well-formed
pairs `pairWord x y` with identical components (`x = y`, representing balanced `+1`/`-1` pairs). -/
def lst22EqualPairLang (u : PNP.HeytingRefutationLattice.Word) : Bool :=
  PNP.HeytingRefutationLattice.isPairWord u &&
    (PNP.HeytingRefutationLattice.fstWord u == PNP.HeytingRefutationLattice.sndWord u)

/-- Canonical `Type 0` balanced-pair transducer on `Word`: swaps paired coordinates and duplicates
unpaired words into canonical self-paired inputs (`lst22EqualPairLang` fixed points). -/
def lst22BalancedDualPair (u : PNP.HeytingRefutationLattice.Word) : PNP.HeytingRefutationLattice.Word :=
  if PNP.HeytingRefutationLattice.isPairWord u then
    PNP.HeytingRefutationLattice.pairWord
      (PNP.HeytingRefutationLattice.sndWord u)
      (PNP.HeytingRefutationLattice.fstWord u)
  else
    PNP.HeytingRefutationLattice.pairWord u u

/-- **`Section 3` Physical `Type 0` `BinaryMachine` Realizations:**
Constructive polynomial-time `BinaryMachine` decider (`BMDecidableInP lst22EqualPairLang`) and
transducer (`BMPolyTimeFn lst22BalancedDualPair`) via `PNP.HeytingFPBinaryBridge`, preserving
self-paired balance without `OracleRAM` or classical choice axioms. -/
theorem lst22_type0_binaryMachine_witnesses :
    PNP.HeytingFPBinaryBridge.BMDecidableInP lst22EqualPairLang ∧
    PNP.HeytingFPBinaryBridge.BMPolyTimeFn lst22BalancedDualPair ∧
    (∀ u : PNP.HeytingRefutationLattice.Word,
      lst22EqualPairLang u = true → lst22BalancedDualPair u = u) ∧
    (∀ u : PNP.HeytingRefutationLattice.Word,
      PNP.HeytingRefutationLattice.isPairWord u = false →
      lst22EqualPairLang (lst22BalancedDualPair u) = true) := by
  have hdec_fn : PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun u => [lst22EqualPairLang u]) := by
    refine (PNP.HeytingFPBinaryBridge.bmPolyTimeFn_iteBool
      PNP.HeytingFPBinaryBridge.bmPolyTimeFn_isPairWord
      (PNP.HeytingFPBinaryBridge.bmPolyTimeFn_eq
        PNP.HeytingFPBinaryBridge.bmPolyTimeFn_fst
        PNP.HeytingFPBinaryBridge.bmPolyTimeFn_snd)
      (PNP.HeytingFPBinaryBridge.bmPolyTimeFn_const [false])).of_eq fun u => ?_
    dsimp only [lst22EqualPairLang]
    cases PNP.HeytingRefutationLattice.isPairWord u <;> rfl
  have hdual_fn : PNP.HeytingFPBinaryBridge.BMPolyTimeFn lst22BalancedDualPair := by
    exact (PNP.HeytingFPBinaryBridge.bmPolyTimeFn_iteBool
      PNP.HeytingFPBinaryBridge.bmPolyTimeFn_isPairWord
      (PNP.HeytingFPBinaryBridge.bmPolyTimeFn_pair
        PNP.HeytingFPBinaryBridge.bmPolyTimeFn_snd
        PNP.HeytingFPBinaryBridge.bmPolyTimeFn_fst)
      (PNP.HeytingFPBinaryBridge.bmPolyTimeFn_pair
        PNP.HeytingFPBinaryBridge.bmPolyTimeFn_id
        PNP.HeytingFPBinaryBridge.bmPolyTimeFn_id))
  refine ⟨bmPolyTimeBool_to_bmDecidableInP hdec_fn, hdual_fn, ?_, ?_⟩
  · intro u hu
    dsimp only [lst22EqualPairLang] at hu
    rw [Bool.and_eq_true, beq_iff_eq] at hu
    have hpair : PNP.HeytingRefutationLattice.pairWord (PNP.HeytingRefutationLattice.fstWord u)
        (PNP.HeytingRefutationLattice.sndWord u) = u := by
      simpa [PNP.HeytingRefutationLattice.isPairWord, beq_iff_eq] using hu.1
    rw [← hu.2] at hpair
    dsimp only [lst22BalancedDualPair]
    simp only [hu.1, ↓reduceIte, ← hu.2, hpair]
  · intro u hu
    simp only [lst22BalancedDualPair, lst22EqualPairLang, hu, Bool.false_eq_true, ↓reduceIte,
      PNP.HeytingRefutationLattice.isPairWord_pairWord,
      PNP.HeytingRefutationLattice.fstWord_pairWord,
      PNP.HeytingRefutationLattice.sndWord_pairWord, beq_self_eq_true]
    rfl

end PNP.LST22HigherDepthBarrierCore
