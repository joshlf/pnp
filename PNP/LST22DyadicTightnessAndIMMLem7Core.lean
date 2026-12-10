/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.LST22UPTAndIMMLopsidedCore

/-!
# Dyadic `Claim 15` / `Theorem 3` Part 2 & Greedy-Permuted `IMM` (`Lemma 7`)

This module completes Sections 2–3 of Nutan Limaye, Srikanth Srinivasan, and Sébastien Tavenas,
*On the Partial Derivative Method Applied to Lopsided Set-Multilinear Polynomials* (*CCC* 2022,
LIPIcs Vol. 234, Art. 32, `https://doi.org/10.4230/LIPIcs.CCC.2022.32`; ECCC Report TR22-090,
`https://eccc.weizmann.ac.il/report/2022/090/`), building on `PNP.LST22UPTAndIMMLopsidedCore`:

1. **`Claim 15` Inductive Dyadic Formula Construction (`Section 1`):**
   - For every integer bit-length signature `b : Fin d → ℤ` and every valid reduced `WTree` `T`
     on `S`, constructs a matching `M : ValidMatch b S` and for every boundary target
     `τ : AllBit b → Bool` a well-formed `GenFormula F b` of product-depth `≤ T.depth`,
     `leafCount ≤ S.card * 2 ^ (T.natPathBias b / 2)`, and `eval = matchPoly F b S M τ`.
2. **`Lemma 14` & Pure-`ℚ` `Theorem 3` Part 2 (`Section 2`):**
   - Deduces full-rank dyadic achievability (`lst22_lemma14_genWordVar_full_rank` and
     `lst22_lemma14_wordVar_full_rank`) and proves the pure-`ℚ` dyadic `Theorem 3` Part 2
     (`lst22_theorem3_part2_wordSig`, `lst22_theorem3_part2_genWordVar`) via `d * 2 ^ d ≤ 3 ^ d`
     and factor-2 rational tree-bias rounding.
3. **Greedy-Permuted `IMM` Projection `Lemma 7` (`Section 3–4`):**
   - Constructs a greedy sign-alternating permutation `greedyAltPerm w : Equiv.Perm (Fin d)`
     bounding all prefix sums in magnitude by `K := greedyBound w = max (max_i |w i|) |∑ w i|`
     (so when `|∑ w i| ≤ 1` and `0 < d`, `4 ^ K = max_i 4 ^ |w i|`), lifts negative-sum
     words via `negateWord` + `Matrix.rank_transpose`, proves two-pass canonical uniqueness for
     the 6-case permuted `IMM` stack projection `immWordPolyPerm F hw`, establishes exact
     relative rank `(1 / 2) ^ |∑ w i|`, and deduces `lst22_lemma7_imm_setMultilin_lb` and
     `lst22_lemma7_imm_constDepth_lb` via `Theorem 3` Part 1.
-/

set_option autoImplicit false

namespace PNP.LST22DyadicTightnessAndIMMLem7Core

open scoped BigOperators
open Matrix
open PNP.IteratedMatrixMultCore
open PNP.PartialDerivMatrixRankBounds
open PNP.LSTSetMultilinearImbalancedCore
open PNP.LSTConstantDepthConversionCore
open PNP.LST22TreebiasDirichletCore
open PNP.LST22UPTAndIMMLopsidedCore

/-! ## Section 1: Floor/Ceiling Helpers, Parity Identities, & `Claim 15` (`matchPoly`) -/

/-- Rational floor on nonnegative rationals (`⌊r⌋₊`), returning `0` on `r ≤ 0`. -/
def qFloor (r : ℚ) : Nat :=
  r.num.toNat / r.den

/-- Rational ceiling on nonnegative rationals (`⌈r⌉₊`), returning `0` on `r ≤ 0`. -/
def qCeil (r : ℚ) : Nat :=
  (r.num.toNat + r.den - 1) / r.den

/-- `qFloor r ≤ r` for `0 ≤ r`. -/
theorem qFloor_le {r : ℚ} (hr : 0 ≤ r) : ((qFloor r : Nat) : ℚ) ≤ r := by
  have hden_pos : (0 : ℚ) < (r.den : ℚ) := by exact_mod_cast r.den_pos
  have hnum_nn : (0 : ℤ) ≤ r.num := Rat.num_nonneg.mpr hr
  have hdiv : ((qFloor r * r.den : Nat) : ℚ) ≤ (r.num.toNat : ℚ) := by
    exact_mod_cast Nat.div_mul_le_self r.num.toNat r.den
  have hnum_q : (r.num.toNat : ℚ) = (r.num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg hnum_nn
  rw [Nat.cast_mul] at hdiv
  nth_rw 2 [← Rat.num_div_den r]
  rw [le_div_iff₀ hden_pos, ← hnum_q]
  exact hdiv

/-- `r < qFloor r + 1` for `0 ≤ r`. -/
theorem lt_qFloor_add_one {r : ℚ} (hr : 0 ≤ r) : r < ((qFloor r : Nat) : ℚ) + 1 := by
  have hden_pos : (0 : ℚ) < (r.den : ℚ) := by exact_mod_cast r.den_pos
  have hnum_nn : (0 : ℤ) ≤ r.num := Rat.num_nonneg.mpr hr
  have hdiv_lt : r.num.toNat < (qFloor r + 1) * r.den := by
    have hdm := Nat.div_add_mod r.num.toNat r.den
    have hmod := Nat.mod_lt r.num.toNat r.den_pos
    dsimp only [qFloor]
    nlinarith
  have hdiv_q : (r.num.toNat : ℚ) < ((qFloor r : ℚ) + 1) * (r.den : ℚ) := by
    have : (r.num.toNat : ℚ) < (((qFloor r + 1) * r.den : Nat) : ℚ) := by exact_mod_cast hdiv_lt
    push_cast at this; exact this
  have hnum_q : (r.num.toNat : ℚ) = (r.num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg hnum_nn
  nth_rw 1 [← Rat.num_div_den r]
  rw [div_lt_iff₀ hden_pos, ← hnum_q]
  exact hdiv_q

/-- `r ≤ qCeil r` for `0 ≤ r`. -/
theorem le_qCeil {r : ℚ} (hr : 0 ≤ r) : r ≤ ((qCeil r : Nat) : ℚ) := by
  have hden_pos : (0 : ℚ) < (r.den : ℚ) := by exact_mod_cast r.den_pos
  have hnum_nn : (0 : ℤ) ≤ r.num := Rat.num_nonneg.mpr hr
  have hdiv_ge : r.num.toNat ≤ qCeil r * r.den := by
    have hdm := Nat.div_add_mod (r.num.toNat + r.den - 1) r.den
    have hmod := Nat.mod_lt (r.num.toNat + r.den - 1) r.den_pos
    have hdp := r.den_pos
    dsimp only [qCeil] at hdm ⊢
    rw [Nat.mul_comm]
    omega
  have hdiv_q : (r.num.toNat : ℚ) ≤ (qCeil r : ℚ) * (r.den : ℚ) := by
    exact_mod_cast hdiv_ge
  have hnum_q : (r.num.toNat : ℚ) = (r.num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg hnum_nn
  nth_rw 1 [← Rat.num_div_den r]
  rw [div_le_iff₀ hden_pos, ← hnum_q]
  exact hdiv_q

/-- `qCeil r < r + 1` for `0 ≤ r`. -/
theorem qCeil_lt_add_one {r : ℚ} (hr : 0 ≤ r) : ((qCeil r : Nat) : ℚ) < r + 1 := by
  rcases eq_or_lt_of_le hr with rfl | hpos
  · have hz : qCeil 0 = 0 := by simp [qCeil]
    simp [hz]
  · have hden_pos : (0 : ℚ) < (r.den : ℚ) := by exact_mod_cast r.den_pos
    have hnum_pos : (0 : ℤ) < r.num := Rat.num_pos.mpr hpos
    have hnum_nat_pos : 1 ≤ r.num.toNat := by omega
    have hmul : qCeil r * r.den < r.num.toNat + r.den := by
      have hle : qCeil r * r.den ≤ r.num.toNat + r.den - 1 := Nat.div_mul_le_self _ _
      have hdp := r.den_pos
      omega
    have hmul_q : (qCeil r : ℚ) * (r.den : ℚ) < (r.num.toNat : ℚ) + (r.den : ℚ) := by
      exact_mod_cast hmul
    have hnum_q : (r.num.toNat : ℚ) = (r.num : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg hnum_pos.le
    nth_rw 2 [← Rat.num_div_den r]
    rw [← div_add_same hden_pos.ne' (a := (r.num : ℚ)), lt_div_iff₀ hden_pos, ← hnum_q]
    exact hmul_q

/-- `qFloor r ≤ qCeil r` and `qCeil r ≤ qFloor r + 1` for `0 ≤ r`. -/
theorem qFloor_le_qCeil {r : ℚ} (hr : 0 ≤ r) : qFloor r ≤ qCeil r ∧ qCeil r ≤ qFloor r + 1 := by
  have h1 := qFloor_le hr
  have h2 := lt_qFloor_add_one hr
  have h3 := le_qCeil hr
  have h4 := qCeil_lt_add_one hr
  have hq1 : ((qFloor r : Nat) : ℚ) ≤ (qCeil r : Nat) := h1.trans h3
  have hq2 : ((qCeil r : Nat) : ℚ) < ((qFloor r + 1 : Nat) : ℚ) + 1 := by
    push_cast; linarith
  refine ⟨by exact_mod_cast hq1, ?_⟩
  have hlt : qCeil r < qFloor r + 2 := by
    exact_mod_cast (by push_cast; linarith :
      ((qCeil r : Nat) : ℚ) < ((qFloor r + 2 : Nat) : ℚ))
  omega

/-- Elementary combinatorics inequality `d * 2 ^ d ≤ 3 ^ d` for all `d : Nat`. -/
theorem nat_mul_two_pow_le_three_pow (d : Nat) : d * 2 ^ d ≤ 3 ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
      by_cases hd0 : d = 0
      · subst hd0; decide
      · by_cases hd1 : d = 1
        · subst hd1; decide
        · have h2 : 2 * (d + 1) ≤ 3 * d := by omega
          calc (d + 1) * 2 ^ (d + 1) = (2 * (d + 1)) * 2 ^ d := by ring
            _ ≤ (3 * d) * 2 ^ d := Nat.mul_le_mul_right _ h2
            _ = 3 * (d * 2 ^ d) := by ring
            _ ≤ 3 * 3 ^ d := Nat.mul_le_mul_left 3 ih
            _ = 3 ^ (d + 1) := by ring

private theorem validMatch_cards {d : Nat} {b : Fin d → ℤ} {S : Finset (Fin d)}
    (M : ValidMatch b S) :
    M.jPos.card = min (genPosBits b S) (genNegBits b S) ∧
    M.jNeg.card = min (genPosBits b S) (genNegBits b S) ∧
    (posBitSet b S \ M.jPos).card + (negBitSet b S \ M.jNeg).card =
      (genSignedWeight b S).natAbs ∧
    ((posBitSet b S \ M.jPos).card : ℤ) - ((negBitSet b S \ M.jNeg).card : ℤ) =
      genSignedWeight b S := by
  have hp_card := card_posBitSet b S
  have hn_card := card_negBitSet b S
  have hjp_sd : (posBitSet b S \ M.jPos).card + M.jPos.card = genPosBits b S := by
    rw [← hp_card]; exact Finset.card_sdiff_add_card_eq_card M.jPos_sub
  have hjn_sd : (negBitSet b S \ M.jNeg).card + M.jNeg.card = genNegBits b S := by
    rw [← hn_card]; exact Finset.card_sdiff_add_card_eq_card M.jNeg_sub
  have heq := M.card_eq
  have hsgn := genSignedWeight_eq_sub b S
  by_cases hpn : genNegBits b S ≤ genPosBits b S
  · have hsat := M.saturate_pos hpn
    have hjn_c : M.jNeg.card = genNegBits b S := by rw [hsat, hn_card]
    have hmin : min (genPosBits b S) (genNegBits b S) = genNegBits b S := min_eq_right hpn
    refine ⟨by omega, by omega, by omega, by rw [hsgn]; omega⟩
  · have hnp : genPosBits b S ≤ genNegBits b S := by omega
    have hsat := M.saturate_neg hnp
    have hjp_c : M.jPos.card = genPosBits b S := by rw [hsat, hp_card]
    have hmin : min (genPosBits b S) (genNegBits b S) = genPosBits b S := min_eq_left hnp
    refine ⟨by omega, by omega, by omega, by rw [hsgn]; omega⟩

private theorem matchCond_iff_all_pos_neg {d : Nat} {b : Fin d → ℤ} {S : Finset (Fin d)}
    (M : ValidMatch b S) (τ : AllBit b → Bool) (g : AllBit b → Bool) :
    MatchCond M τ g ↔
      (∀ x ∈ M.jPos, g x = g (M.π x)) ∧
      (∀ x ∈ posBitSet b S \ M.jPos, g x = τ x) ∧
      (∀ y ∈ negBitSet b S \ M.jNeg, g y = τ y) := by
  have hcards := validMatch_cards M
  have hp_card := card_posBitSet b S
  have hn_card := card_negBitSet b S
  have hjp_sd : (posBitSet b S \ M.jPos).card + M.jPos.card = genPosBits b S := by
    rw [← hp_card]; exact Finset.card_sdiff_add_card_eq_card M.jPos_sub
  have hjn_sd : (negBitSet b S \ M.jNeg).card + M.jNeg.card = genNegBits b S := by
    rw [← hn_card]; exact Finset.card_sdiff_add_card_eq_card M.jNeg_sub
  unfold MatchCond
  by_cases hpn : genNegBits b S ≤ genPosBits b S
  · rw [ite_eq_left hpn]
    have hrem0 : negBitSet b S \ M.jNeg = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [hrem0]
  · rw [ite_eq_right hpn]
    have hrem0 : posBitSet b S \ M.jPos = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [hrem0]

private theorem bitSet_biUnion_eq {d : Nat} {ι : Type} [DecidableEq ι]
    (b : Fin d → ℤ) (s : Finset ι) (f : ι → Finset (Fin d)) :
    bitSet b (s.biUnion f) = s.biUnion (fun k => bitSet b (f k)) := by
  ext p
  simp only [bitSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]

private theorem posBitSet_biUnion_eq {d : Nat} {ι : Type} [DecidableEq ι]
    (b : Fin d → ℤ) (s : Finset ι) (f : ι → Finset (Fin d)) :
    posBitSet b (s.biUnion f) = s.biUnion (fun k => posBitSet b (f k)) := by
  ext p
  simp only [posBitSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨k, hk, hmem⟩, hpos⟩; exact ⟨k, hk, hmem, hpos⟩
  · rintro ⟨k, hk, hmem, hpos⟩; exact ⟨⟨k, hk, hmem⟩, hpos⟩

private theorem negBitSet_biUnion_eq {d : Nat} {ι : Type} [DecidableEq ι]
    (b : Fin d → ℤ) (s : Finset ι) (f : ι → Finset (Fin d)) :
    negBitSet b (s.biUnion f) = s.biUnion (fun k => negBitSet b (f k)) := by
  ext p
  simp only [negBitSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨k, hk, hmem⟩, hneg⟩; exact ⟨k, hk, hmem, hneg⟩
  · rintro ⟨k, hk, hmem, hneg⟩; exact ⟨⟨k, hk, hmem⟩, hneg⟩

private noncomputable def assignSplitEquivOfEq {d : Nat} (b : Fin d → ℤ) {k : Nat}
    {S : Finset (Fin d)} (sub : Fin k → Finset (Fin d))
    (hdisj : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint sub)
    (huni : Finset.univ.biUnion sub = S) :
    AssignOn b S ≃ (∀ j : Fin k, AssignOn b (sub j)) := by
  classical
  have hmem_bit : ∀ (j : Fin k) (p : AllBit b),
      p ∈ bitSet b (sub j) → p ∈ bitSet b S := fun j p hp =>
    Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, huni ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩⟩
  refine
    { toFun := fun a j ⟨p, hp⟩ => a ⟨p, hmem_bit j p hp⟩
      invFun := fun f ⟨p, hp⟩ =>
        have hex : ∃ j : Fin k, p ∈ bitSet b (sub j) := by
          have hpU : p.1 ∈ Finset.univ.biUnion sub := huni ▸ (Finset.mem_filter.mp hp).2
          obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hpU
          exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
        f (Classical.choose hex) ⟨p, Classical.choose_spec hex⟩
      left_inv := fun a => by
        ext ⟨p, hp⟩
        rfl
      right_inv := fun f => by
        ext j ⟨p, hp⟩
        dsimp only
        have hex : ∃ j' : Fin k, p ∈ bitSet b (sub j') := ⟨j, hp⟩
        let j' := Classical.choose hex
        have hj' : p ∈ bitSet b (sub j') := Classical.choose_spec hex
        have hj_eq : j' = j := by
          by_contra hne
          have hd := hdisj (Finset.mem_univ j') (Finset.mem_univ j) hne
          exact Finset.disjoint_left.mp hd (Finset.mem_filter.mp hj').2
            (Finset.mem_filter.mp hp).2
        subst hj_eq
        rfl }

private theorem assignExt_split_apply {d : Nat} (b : Fin d → ℤ) {k : Nat}
    {S : Finset (Fin d)} (sub : Fin k → Finset (Fin d))
    (hdisj : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint sub)
    (huni : Finset.univ.biUnion sub = S)
    (a : AssignOn b S) (j : Fin k) {p : AllBit b} (hp : p ∈ bitSet b (sub j)) :
    assignExt (assignSplitEquivOfEq b sub hdisj huni a j) p = assignExt a p := by
  have hpS : p ∈ bitSet b S :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, huni ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩⟩
  rw [assignExt, assignExt]
  simp only [hp, hpS, ↓reduceDIte]
  rfl

private theorem list_sum_fin_getElem {α : Type} (l : List α) (g : α → Nat) :
    (∑ k : Fin l.length, g l[k]) = (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
      simp only [Fin.sum_univ_succ, List.length_cons, List.map_cons, List.sum_cons, ← ih]
      rfl

private theorem matchPoly_prod_children (F : Type) [Field F] {d m : Nat}
    (b : Fin d → ℤ) {S : Finset (Fin d)} (sub : Fin m → Finset (Fin d))
    (hdisj : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint sub)
    (huni : Finset.univ.biUnion sub = S)
    (Mk : ∀ k : Fin m, ValidMatch b (sub k)) (τ : AllBit b → Bool) :
    (∏ k : Fin m, matchPoly F b (sub k) (Mk k) τ) =
      open Classical in
      ∑ a : AssignOn b S,
        if ∀ k : Fin m, MatchCond (Mk k) τ (assignExt a) then
          bitsToMonom F b S (assignExt a)
        else 0 := by
  classical
  unfold matchPoly
  let eqv : AssignOn b S ≃ (∀ k : Fin m, AssignOn b (sub k)) :=
    assignSplitEquivOfEq b sub hdisj huni
  rw [Fintype.prod_sum, ← Equiv.sum_comp eqv]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hcongr_k : ∀ k : Fin m, ∀ p ∈ bitSet b (sub k),
      assignExt (eqv a k) p = assignExt a p := fun k _ hp =>
    assignExt_split_apply b sub hdisj huni a k hp
  have hcond_iff : (∀ k : Fin m, MatchCond (Mk k) τ (assignExt (eqv a k))) ↔
      ∀ k : Fin m, MatchCond (Mk k) τ (assignExt a) := by
    refine forall_congr' fun k => ?_
    have hiff := matchCond_iff_all_pos_neg (Mk k) τ
    rw [hiff, hiff]
    have hp_congr : ∀ x ∈ (Mk k).jPos,
        assignExt (eqv a k) x = assignExt a x ∧
        assignExt (eqv a k) ((Mk k).π x) = assignExt a ((Mk k).π x) := fun x hx => by
      refine ⟨hcongr_k k x ?_, hcongr_k k ((Mk k).π x) ?_⟩
      · rw [bitSet_eq_pos_union_neg]; exact Finset.mem_union_left _ ((Mk k).jPos_sub hx)
      · rw [bitSet_eq_pos_union_neg]
        exact Finset.mem_union_right _ ((Mk k).jNeg_sub ((Mk k).map_pos x hx).1)
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨fun x hx => ?_, fun x hx => ?_, fun y hy => ?_⟩
    · rw [← (hp_congr x hx).1, ← (hp_congr x hx).2]; exact h1 x hx
    · rw [← hcongr_k k x (by
        rw [bitSet_eq_pos_union_neg]; exact Finset.mem_union_left _ (Finset.mem_sdiff.mp hx).1)]
      exact h2 x hx
    · rw [← hcongr_k k y (by
        rw [bitSet_eq_pos_union_neg]; exact Finset.mem_union_right _ (Finset.mem_sdiff.mp hy).1)]
      exact h3 y hy
    · rw [(hp_congr x hx).1, (hp_congr x hx).2]; exact h1 x hx
    · rw [hcongr_k k x (by
        rw [bitSet_eq_pos_union_neg]; exact Finset.mem_union_left _ (Finset.mem_sdiff.mp hx).1)]
      exact h2 x hx
    · rw [hcongr_k k y (by
        rw [bitSet_eq_pos_union_neg]; exact Finset.mem_union_right _ (Finset.mem_sdiff.mp hy).1)]
      exact h3 y hy
  by_cases hc : ∀ k : Fin m, MatchCond (Mk k) τ (assignExt a)
  · have hc' : ∀ k : Fin m, MatchCond (Mk k) τ (assignExt (eqv a k)) := hcond_iff.mpr hc
    rw [ite_eq_left hc]
    calc (∏ k : Fin m,
          if MatchCond (Mk k) τ (assignExt (eqv a k)) then
            bitsToMonom F b (sub k) (assignExt (eqv a k))
          else 0)
        = ∏ k : Fin m, bitsToMonom F b (sub k) (assignExt a) := by
            refine Finset.prod_congr rfl fun k _ => ?_
            rw [ite_eq_left (hc' k)]
            exact bitsToMonom_congr F b (sub k) fun p hp => hcongr_k k p hp
      _ = bitsToMonom F b S (assignExt a) := by
          subst huni
          exact (bitsToMonom_biUnion F b Finset.univ sub hdisj (assignExt a)).symm
  · have hc' : ¬ ∀ k : Fin m, MatchCond (Mk k) τ (assignExt (eqv a k)) :=
      fun h => hc (hcond_iff.mp h)
    push Not at hc'
    obtain ⟨k0, hk0⟩ := hc'
    rw [ite_eq_right hc]
    exact Finset.prod_eq_zero (Finset.mem_univ k0) (ite_eq_right hk0)

private theorem lst22_claim15_node_eval (F : Type) [Field F] {d mLen : Nat}
    (b : Fin d → ℤ) {S : Finset (Fin d)} (sub : Fin mLen → Finset (Fin d))
    (hdisj_sub : ((Finset.univ : Finset (Fin mLen)) : Set (Fin mLen)).PairwiseDisjoint sub)
    (hS_biUnion : Finset.univ.biUnion sub = S)
    (Mk : ∀ k : Fin mLen, ValidMatch b (sub k))
    (posRem negRem J₂Pos J₂Neg : Finset (AllBit b))
    (hposRem_def : posRem = Finset.univ.biUnion fun k => posBitSet b (sub k) \ (Mk k).jPos)
    (hnegRem_def : negRem = Finset.univ.biUnion fun k => negBitSet b (sub k) \ (Mk k).jNeg)
    (hposRem_sub : posRem ⊆ posBitSet b S) (hnegRem_sub : negRem ⊆ negBitSet b S)
    (hJ2P_sub : J₂Pos ⊆ posRem) (hJ2N_sub : J₂Neg ⊆ negRem)
    (e : ↥J₂Pos ≃ ↥J₂Neg) (M_u : ValidMatch b S) (τ : AllBit b → Bool)
    (hMu_jPos : M_u.jPos = (Finset.univ.biUnion fun k => (Mk k).jPos) ∪ J₂Pos)
    (hMu_jNeg : M_u.jNeg = (Finset.univ.biUnion fun k => (Mk k).jNeg) ∪ J₂Neg)
    (hdisj_J1_posRem : Disjoint (Finset.univ.biUnion fun k => (Mk k).jPos) posRem)
    (hdisj_J1_negRem : Disjoint (Finset.univ.biUnion fun k => (Mk k).jNeg) negRem)
    (hpos_union_all : (Finset.univ.biUnion fun k => (Mk k).jPos) ∪ posRem = posBitSet b S)
    (hneg_union_all : (Finset.univ.biUnion fun k => (Mk k).jNeg) ∪ negRem = negBitSet b S)
    (hMu_π_jPos : ∀ k : Fin mLen, ∀ x ∈ (Mk k).jPos, M_u.π x = (Mk k).π x)
    (hMu_π_j2Pos : ∀ (x : AllBit b) (hx : x ∈ J₂Pos), M_u.π x = (e ⟨x, hx⟩).1)
    (F_ch : (↥J₂Pos → Bool) → Fin mLen → GenFormula F b)
    (hF_ch_ev : ∀ σ k,
      (F_ch σ k).eval = matchPoly F b (sub k) (Mk k) (fun z =>
        if h1 : z ∈ J₂Pos then σ ⟨z, h1⟩
        else if h2 : z ∈ J₂Neg then σ (e.symm ⟨z, h2⟩)
        else τ z)) :
    (GenFormula.sum S ((Finset.univ : Finset (↥J₂Pos → Bool)).toList.map fun σ =>
        GenFormula.prod S (List.ofFn fun k => F_ch σ k))).eval = matchPoly F b S M_u τ := by
  classical
  let τSub : (↥J₂Pos → Bool) → AllBit b → Bool := fun σ z =>
    if h1 : z ∈ J₂Pos then σ ⟨z, h1⟩
    else if h2 : z ∈ J₂Neg then σ (e.symm ⟨z, h2⟩)
    else τ z
  let hdisj_J1_J2P : Disjoint (Finset.univ.biUnion fun k => (Mk k).jPos) J₂Pos :=
    Finset.disjoint_of_subset_right hJ2P_sub hdisj_J1_posRem
  let hdisj_J1_J2N : Disjoint (Finset.univ.biUnion fun k => (Mk k).jNeg) J₂Neg :=
    Finset.disjoint_of_subset_right hJ2N_sub hdisj_J1_negRem
  have hF_sum : (GenFormula.sum S ((Finset.univ : Finset (↥J₂Pos → Bool)).toList.map fun σ =>
      GenFormula.prod S (List.ofFn fun k => F_ch σ k))).eval =
      ∑ σ : ↥J₂Pos → Bool,
        (GenFormula.prod S (List.ofFn fun k => F_ch σ k)).eval := by
    simp only [GenFormula.eval_sum, List.map_map, Function.comp_def]
    rw [← List.sum_toFinset _ (Finset.nodup_toList _)]
    simp
  rw [hF_sum]
  have hterm_ev : ∀ σ : ↥J₂Pos → Bool,
      (GenFormula.prod S (List.ofFn fun k => F_ch σ k)).eval =
        ∏ k : Fin mLen, matchPoly F b (sub k) (Mk k) (τSub σ) := fun σ => by
    simp only [GenFormula.eval_prod, List.map_ofFn, List.prod_ofFn, Function.comp_def]
    exact Finset.prod_congr rfl fun k _ => hF_ch_ev σ k
  simp_rw [hterm_ev]
  have hprod_sum : ∀ σ : ↥J₂Pos → Bool,
      (∏ k : Fin mLen, matchPoly F b (sub k) (Mk k) (τSub σ)) =
        ∑ a : AssignOn b S,
          if (∀ k : Fin mLen, MatchCond (Mk k) (τSub σ) (assignExt a)) then
            bitsToMonom F b S (assignExt a)
          else 0 := fun σ =>
    matchPoly_prod_children F b sub hdisj_sub hS_biUnion Mk (τSub σ)
  simp_rw [hprod_sum]
  rw [Finset.sum_comm]
  unfold matchPoly
  refine Finset.sum_congr rfl fun a _ => ?_
  have hσ_iff : ∀ σ : ↥J₂Pos → Bool,
      (∀ k : Fin mLen, MatchCond (Mk k) (τSub σ) (assignExt a)) ↔
        (MatchCond M_u τ (assignExt a) ∧ σ = fun x => assignExt a x.1) := by
    intro σ
    have hMu_iff := matchCond_iff_all_pos_neg M_u τ (assignExt a)
    constructor
    · intro hall
      have hσ_eq : σ = fun x => assignExt a x.1 := by
        ext ⟨x, hx⟩
        have hx_rem : x ∈ posRem := hJ2P_sub hx
        rw [hposRem_def] at hx_rem
        rcases Finset.mem_biUnion.mp hx_rem with ⟨k, _, hxk⟩
        have hk := (matchCond_iff_all_pos_neg (Mk k) (τSub σ) (assignExt a)).mp (hall k)
        have heq := hk.2.1 x hxk
        dsimp only [τSub] at heq
        simp only [hx, ↓reduceDIte] at heq
        exact heq.symm
      refine ⟨hMu_iff.mpr ⟨fun x hx => ?_, fun x hx => ?_, fun y hy => ?_⟩, hσ_eq⟩
      · rw [hMu_jPos] at hx
        rcases Finset.mem_union.mp hx with hx1 | hx2
        · rcases Finset.mem_biUnion.mp hx1 with ⟨k, _, hxk⟩
          rw [hMu_π_jPos k x hxk]
          exact ((matchCond_iff_all_pos_neg (Mk k) (τSub σ) (assignExt a)).mp
            (hall k)).1 x hxk
        · rw [hMu_π_j2Pos x hx2]
          have hy2 : (e ⟨x, hx2⟩).1 ∈ J₂Neg := (e ⟨x, hx2⟩).2
          have hy_rem : (e ⟨x, hx2⟩).1 ∈ negRem := hJ2N_sub hy2
          rw [hnegRem_def] at hy_rem
          rcases Finset.mem_biUnion.mp hy_rem with ⟨ky, _, hyk⟩
          have hny_eq := ((matchCond_iff_all_pos_neg (Mk ky) (τSub σ) (assignExt a)).mp
            (hall ky)).2.2 (e ⟨x, hx2⟩).1 hyk
          have hy_np : (e ⟨x, hx2⟩).1 ∉ J₂Pos := fun hp =>
            Finset.disjoint_left.mp (disjoint_posBitSet_negBitSet b S)
              (hposRem_sub (hJ2P_sub hp)) (hnegRem_sub (hJ2N_sub hy2))
          simp only [τSub, hy_np, ↓reduceDIte, hy2] at hny_eq
          have he_sym : e.symm ⟨(e ⟨x, hx2⟩).1, hy2⟩ = ⟨x, hx2⟩ := e.symm_apply_apply ⟨x, hx2⟩
          rw [hσ_eq] at hny_eq
          dsimp only at hny_eq
          rw [he_sym] at hny_eq
          exact hny_eq.symm
      · have hx_pos : x ∈ posBitSet b S := (Finset.mem_sdiff.mp hx).1
        have hx_not : x ∉ M_u.jPos := (Finset.mem_sdiff.mp hx).2
        rw [← hpos_union_all, Finset.mem_union] at hx_pos
        rcases hx_pos with hx1 | hxrem
        · exact absurd (hMu_jPos ▸ Finset.mem_union_left _ hx1) hx_not
        · have hx_nj2 : x ∉ J₂Pos := fun hp => hx_not (hMu_jPos ▸ Finset.mem_union_right _ hp)
          have hx_njn : x ∉ J₂Neg := fun hn =>
            Finset.disjoint_left.mp (disjoint_posBitSet_negBitSet b S)
              (hposRem_sub hxrem) (hnegRem_sub (hJ2N_sub hn))
          rw [hposRem_def] at hxrem
          rcases Finset.mem_biUnion.mp hxrem with ⟨kx, _, hxk⟩
          have hkx := ((matchCond_iff_all_pos_neg (Mk kx) (τSub σ) (assignExt a)).mp
            (hall kx)).2.1 x hxk
          have hτ_eq : τSub σ x = τ x := by
            dsimp only [τSub]
            simp only [hx_nj2, hx_njn, ↓reduceDIte]
          rwa [hτ_eq] at hkx
      · have hy_neg : y ∈ negBitSet b S := (Finset.mem_sdiff.mp hy).1
        have hy_not : y ∉ M_u.jNeg := (Finset.mem_sdiff.mp hy).2
        rw [← hneg_union_all, Finset.mem_union] at hy_neg
        rcases hy_neg with hy1 | hyrem
        · exact absurd (hMu_jNeg ▸ Finset.mem_union_left _ hy1) hy_not
        · have hy_nj2 : y ∉ J₂Neg := fun hn => hy_not (hMu_jNeg ▸ Finset.mem_union_right _ hn)
          have hy_njp : y ∉ J₂Pos := fun hp =>
            Finset.disjoint_left.mp (disjoint_posBitSet_negBitSet b S)
              (hposRem_sub (hJ2P_sub hp)) (hnegRem_sub hyrem)
          rw [hnegRem_def] at hyrem
          rcases Finset.mem_biUnion.mp hyrem with ⟨ky, _, hyk⟩
          have hky := ((matchCond_iff_all_pos_neg (Mk ky) (τSub σ) (assignExt a)).mp
            (hall ky)).2.2 y hyk
          have hτ_eq : τSub σ y = τ y := by
            dsimp only [τSub]
            simp only [hy_njp, hy_nj2, ↓reduceDIte]
          rwa [hτ_eq] at hky
    · rintro ⟨hMu, rfl⟩ k
      rw [matchCond_iff_all_pos_neg]
      rcases hMu_iff.mp hMu with ⟨hMπ, hMp, hMn⟩
      refine ⟨fun x hx => ?_, fun x hx => ?_, fun y hy => ?_⟩
      · have hx1 : x ∈ M_u.jPos :=
          hMu_jPos ▸ Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hx⟩)
        rw [← hMu_π_jPos k x hx]
        exact hMπ x hx1
      · by_cases hx2 : x ∈ J₂Pos
        · dsimp only [τSub]; simp only [hx2, ↓reduceDIte]
        · have hxk_rem : x ∈ posRem :=
            hposRem_def ▸ Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hx⟩
          have hx_njn : x ∉ J₂Neg := fun hn =>
            Finset.disjoint_left.mp (disjoint_posBitSet_negBitSet b S)
              (hposRem_sub hxk_rem) (hnegRem_sub (hJ2N_sub hn))
          have hτ_eq : τSub (fun x => assignExt a x.1) x = τ x := by
            dsimp only [τSub]; simp only [hx2, hx_njn, ↓reduceDIte]
          have hx_sdiff : x ∈ posBitSet b S \ M_u.jPos := by
            refine Finset.mem_sdiff.mpr ⟨hposRem_sub hxk_rem, fun hmem => ?_⟩
            rw [hMu_jPos] at hmem
            rcases Finset.mem_union.mp hmem with h1 | h2
            · exact Finset.disjoint_left.mp hdisj_J1_posRem h1 hxk_rem
            · exact hx2 h2
          rw [hτ_eq]
          exact hMp x hx_sdiff
      · by_cases hy2 : y ∈ J₂Neg
        · have hyk_rem : y ∈ negRem :=
            hnegRem_def ▸ Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hy⟩
          have hy_njp : y ∉ J₂Pos := fun hp =>
            Finset.disjoint_left.mp (disjoint_posBitSet_negBitSet b S)
              (hposRem_sub (hJ2P_sub hp)) (hnegRem_sub hyk_rem)
          dsimp only [τSub]; simp only [hy_njp, ↓reduceDIte, hy2]
          let x0 := (e.symm ⟨y, hy2⟩).1
          have hx0_mem : x0 ∈ M_u.jPos := hMu_jPos ▸ Finset.mem_union_right _ (e.symm ⟨y, hy2⟩).2
          have hπ_x0 : M_u.π x0 = y := by
            dsimp only [x0]
            rw [hMu_π_j2Pos (e.symm ⟨y, hy2⟩).1 (e.symm ⟨y, hy2⟩).2]
            exact congrArg Subtype.val (e.apply_symm_apply ⟨y, hy2⟩)
          have hpair := hMπ x0 hx0_mem
          rw [hπ_x0] at hpair
          exact hpair.symm
        · have hyk_rem : y ∈ negRem :=
            hnegRem_def ▸ Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hy⟩
          have hy_njp : y ∉ J₂Pos := fun hp =>
            Finset.disjoint_left.mp (disjoint_posBitSet_negBitSet b S)
              (hposRem_sub (hJ2P_sub hp)) (hnegRem_sub hyk_rem)
          have hτ_eq : τSub (fun x => assignExt a x.1) y = τ y := by
            dsimp only [τSub]; simp only [hy_njp, hy2, ↓reduceDIte]
          have hy_sdiff : y ∈ negBitSet b S \ M_u.jNeg := by
            refine Finset.mem_sdiff.mpr ⟨hnegRem_sub hyk_rem, fun hmem => ?_⟩
            rw [hMu_jNeg] at hmem
            rcases Finset.mem_union.mp hmem with h1 | h2
            · exact Finset.disjoint_left.mp hdisj_J1_negRem h1 hyk_rem
            · exact hy2 h2
          rw [hτ_eq]
          exact hMn y hy_sdiff
  by_cases ha : MatchCond M_u τ (assignExt a)
  · rw [ite_eq_left ha, Finset.sum_eq_single (fun x : ↥J₂Pos => assignExt a x.1)]
    · rw [ite_eq_left ((hσ_iff _).mpr ⟨ha, rfl⟩)]
    · intro σ _ hne
      exact ite_eq_right fun h => hne ((hσ_iff σ).mp h).2
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · rw [ite_eq_right ha]
    refine Finset.sum_eq_zero fun σ _ => ?_
    exact ite_eq_right fun h => ha ((hσ_iff σ).mp h).1

/-- **`Claim 15` Inductive `GenFormula` Construction (`lst22_claim15_matchPoly_genFormula`):**
For every signed bit-length tuple `b : Fin d → ℤ` and every valid reduced `WTree` `T` on `S`,
there exists `M : ValidMatch b S` such that for every boundary assignment `τ : AllBit b → Bool`,
`matchPoly F b S M τ` is computed by a well-formed `GenFormula F b` of product-depth `≤ T.depth`
and `leafCount ≤ S.card * 2 ^ (T.natPathBias b / 2)`. -/
theorem lst22_claim15_matchPoly_genFormula (F : Type) [Field F] {d : Nat} (b : Fin d → ℤ)
    {S : Finset (Fin d)} {T : WTree (Fin d)} (hV : T.ValidOn S) (hR : T.Reduced) :
    ∃ M : ValidMatch b S, ∀ τ : AllBit b → Bool,
      ∃ Fml : GenFormula F b,
        Fml.WellFormed ∧
        Fml.blockSet = S ∧
        Fml.prodDepth ≤ T.depth ∧
        Fml.leafCount ≤ S.card * 2 ^ (T.natPathBias b / 2) ∧
        Fml.eval = matchPoly F b S M τ := by
  classical
  induction T using WTree.ind generalizing S with
  | leaf i =>
      have hS_eq : S = {i} := by
        have hls := hV.2.2
        simpa [WTree.leafList_leaf] using hls.symm
      subst hS_eq
      have hdisj_pn : ¬ (0 < b i ∧ b i < 0) := fun h => by omega
      let M_leaf : ValidMatch b {i} :=
        { jPos := ∅
          jNeg := ∅
          π := id
          πInv := id
          jPos_sub := Finset.empty_subset _
          jNeg_sub := Finset.empty_subset _
          map_pos := fun _ hx => by simp at hx
          map_neg := fun _ hy => by simp at hy
          saturate_pos := fun hle => by
            symm
            rw [Finset.eq_empty_iff_forall_notMem]
            intro p hp
            have hbi_neg : b i < 0 := by
              have h1 := (Finset.mem_filter.mp hp).2.2
              have h2 := (Finset.mem_filter.mp hp).2.1
              have : p.1 = i := Finset.mem_singleton.mp h2
              rw [this] at h1; exact h1
            have hgp : genPosBits b {i} = 0 := by
              unfold genPosBits genPosIndices
              rw [Finset.filter_singleton, ite_eq_right (by omega), Finset.sum_empty]
            have hgn : genNegBits b {i} = (b i).natAbs := by
              unfold genNegBits genNegIndices
              rw [Finset.filter_singleton, ite_eq_left hbi_neg, Finset.sum_singleton]
            omega
          saturate_neg := fun hle => by
            symm
            rw [Finset.eq_empty_iff_forall_notMem]
            intro p hp
            have hbi_pos : 0 < b i := by
              have h1 := (Finset.mem_filter.mp hp).2.2
              have h2 := (Finset.mem_filter.mp hp).2.1
              have : p.1 = i := Finset.mem_singleton.mp h2
              rw [this] at h1; exact h1
            have hgp : genPosBits b {i} = (b i).natAbs := by
              unfold genPosBits genPosIndices
              rw [Finset.filter_singleton, ite_eq_left hbi_pos, Finset.sum_singleton]
            have hgn : genNegBits b {i} = 0 := by
              unfold genNegBits genNegIndices
              rw [Finset.filter_singleton, ite_eq_right (by omega), Finset.sum_empty]
            omega }
      refine ⟨M_leaf, fun τ => ?_⟩
      let a₀ : AssignOn b {i} := fun ⟨u, _⟩ => τ u
      refine ⟨.var i (bitsEquivFin (b i).natAbs fun j => τ ⟨i, j⟩),
        by simp, by simp, by simp [WTree.depth_leaf], by simp, ?_⟩
      rw [GenFormula.eval_var]
      unfold matchPoly
      have ha₀_match : MatchCond M_leaf τ (assignExt a₀) := by
        rw [matchCond_iff_all_pos_neg]
        refine ⟨fun _ hx => by simp [M_leaf] at hx, ?_, ?_⟩
        · intro x hx
          have hx_bit : x ∈ bitSet b {i} := by
            rw [bitSet_eq_pos_union_neg]; exact Finset.mem_union_left _ (Finset.mem_sdiff.mp hx).1
          simp [assignExt, hx_bit, a₀]
        · intro y hy
          have hy_bit : y ∈ bitSet b {i} := by
            rw [bitSet_eq_pos_union_neg]; exact Finset.mem_union_right _ (Finset.mem_sdiff.mp hy).1
          simp [assignExt, hy_bit, a₀]
      have ha_uniq : ∀ a : AssignOn b {i}, MatchCond M_leaf τ (assignExt a) → a = a₀ := by
        intro a ha
        rw [matchCond_iff_all_pos_neg] at ha
        ext ⟨u, hu⟩
        have hu' : u ∈ posBitSet b {i} ∪ negBitSet b {i} := bitSet_eq_pos_union_neg b {i} ▸ hu
        have ha_eq : a ⟨u, hu⟩ = assignExt a u := by simp [assignExt, hu]
        rw [ha_eq]
        rcases Finset.mem_union.mp hu' with hp | hn
        · exact ha.2.1 u (Finset.mem_sdiff.mpr ⟨hp, by simp [M_leaf]⟩)
        · exact ha.2.2 u (Finset.mem_sdiff.mpr ⟨hn, by simp [M_leaf]⟩)
      rw [Finset.sum_eq_single a₀]
      · rw [ite_eq_left ha₀_match]
        unfold bitsToMonom
        rw [Finset.prod_singleton]
        congr 1
        refine Sigma.ext rfl (heq_of_eq (congrArg (bitsEquivFin (b i).natAbs) (funext fun j => ?_)))
        have hj : (⟨i, j⟩ : AllBit b) ∈ bitSet b {i} :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_singleton_self i⟩
        rw [assignExt]
        simp only [hj, ↓reduceDIte]
        rfl
      · intro a _ hne
        exact ite_eq_right fun hm => hne (ha_uniq a hm)
      · intro hnot; exact absurd (Finset.mem_univ a₀) hnot
  | node cs ih =>
      have hV_ch := WTree.validOn_children hV
      rw [WTree.reduced_node] at hR
      have hc_spec : ∀ k : Fin cs.length,
          ∃ M : ValidMatch b cs[k].leafSet, ∀ τ : AllBit b → Bool,
            ∃ Fml : GenFormula F b,
              Fml.WellFormed ∧
              Fml.blockSet = cs[k].leafSet ∧
              Fml.prodDepth ≤ cs[k].depth ∧
              Fml.leafCount ≤ cs[k].leafSet.card * 2 ^ (cs[k].natPathBias b / 2) ∧
              Fml.eval = matchPoly F b cs[k].leafSet M τ := fun k =>
        ih cs[k] (List.getElem_mem k.isLt) (hV_ch.2.1 cs[k] (List.getElem_mem k.isLt)).1
          (hR.2 cs[k] (List.getElem_mem k.isLt))
      let Mk : (k : Fin cs.length) → ValidMatch b cs[k].leafSet :=
        fun k => Classical.choose (hc_spec k)
      have hMk_spec : ∀ k τ, ∃ Fml : GenFormula F b,
          Fml.WellFormed ∧ Fml.blockSet = cs[k].leafSet ∧ Fml.prodDepth ≤ cs[k].depth ∧
          Fml.leafCount ≤ cs[k].leafSet.card * 2 ^ (cs[k].natPathBias b / 2) ∧
          Fml.eval = matchPoly F b cs[k].leafSet (Mk k) τ :=
        fun k => Classical.choose_spec (hc_spec k)
      have hdisj_sub : ((Finset.univ : Finset (Fin cs.length)) : Set (Fin cs.length)).PairwiseDisjoint
          (fun k => cs[k].leafSet) := fun k₁ _ k₂ _ hne => by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · exact List.pairwise_iff_getElem.mp hV_ch.2.2.1 k₁.val k₂.val k₁.isLt k₂.isLt hlt
        · exact (List.pairwise_iff_getElem.mp hV_ch.2.2.1 k₂.val k₁.val k₂.isLt k₁.isLt hgt).symm
      have hS_biUnion : Finset.univ.biUnion (fun k : Fin cs.length => cs[k].leafSet) = S := by
        rw [← hV_ch.2.2.2]
        have hmem_fold : ∀ (l : List (WTree (Fin d))) (x : Fin d),
            x ∈ l.foldr (fun c acc => c.leafSet ∪ acc) ∅ ↔ ∃ c ∈ l, x ∈ c.leafSet := fun l x => by
          induction l with
          | nil => simp
          | cons a as iha => simp [iha]
        ext x
        rw [Finset.mem_biUnion, hmem_fold]
        constructor
        · rintro ⟨k, _, hx⟩; exact ⟨cs[k], List.getElem_mem k.isLt, hx⟩
        · rintro ⟨c, hc, hx⟩
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
          exact ⟨⟨i, hi⟩, Finset.mem_univ _, hx⟩
      let J₁Pos : Finset (AllBit b) := Finset.univ.biUnion fun k => (Mk k).jPos
      let J₁Neg : Finset (AllBit b) := Finset.univ.biUnion fun k => (Mk k).jNeg
      let posSurp : Fin cs.length → Finset (AllBit b) :=
        fun k => posBitSet b cs[k].leafSet \ (Mk k).jPos
      let negSurp : Fin cs.length → Finset (AllBit b) :=
        fun k => negBitSet b cs[k].leafSet \ (Mk k).jNeg
      let posRem : Finset (AllBit b) := Finset.univ.biUnion posSurp
      let negRem : Finset (AllBit b) := Finset.univ.biUnion negSurp
      have hdisj_posBit : ((Finset.univ : Finset (Fin cs.length)) : Set (Fin cs.length)).PairwiseDisjoint
          (fun k => posBitSet b cs[k].leafSet) := fun k₁ _ k₂ _ hne =>
        Finset.disjoint_left.mpr fun p h1 h2 =>
          Finset.disjoint_left.mp (hdisj_sub (Finset.mem_univ k₁) (Finset.mem_univ k₂) hne)
            (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
      have hdisj_negBit : ((Finset.univ : Finset (Fin cs.length)) : Set (Fin cs.length)).PairwiseDisjoint
          (fun k => negBitSet b cs[k].leafSet) := fun k₁ _ k₂ _ hne =>
        Finset.disjoint_left.mpr fun p h1 h2 =>
          Finset.disjoint_left.mp (hdisj_sub (Finset.mem_univ k₁) (Finset.mem_univ k₂) hne)
            (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
      have hdisj_jPos : ((Finset.univ : Finset (Fin cs.length)) : Set (Fin cs.length)).PairwiseDisjoint
          (fun k => (Mk k).jPos) := fun k₁ h1 k₂ h2 hne =>
        (hdisj_posBit h1 h2 hne).mono (Mk k₁).jPos_sub (Mk k₂).jPos_sub
      have hdisj_jNeg : ((Finset.univ : Finset (Fin cs.length)) : Set (Fin cs.length)).PairwiseDisjoint
          (fun k => (Mk k).jNeg) := fun k₁ h1 k₂ h2 hne =>
        (hdisj_negBit h1 h2 hne).mono (Mk k₁).jNeg_sub (Mk k₂).jNeg_sub
      have hdisj_posSurp : ((Finset.univ : Finset (Fin cs.length)) : Set (Fin cs.length)).PairwiseDisjoint
          posSurp := fun k₁ h1 k₂ h2 hne =>
        (hdisj_posBit h1 h2 hne).mono Finset.sdiff_subset Finset.sdiff_subset
      have hdisj_negSurp : ((Finset.univ : Finset (Fin cs.length)) : Set (Fin cs.length)).PairwiseDisjoint
          negSurp := fun k₁ h1 k₂ h2 hne =>
        (hdisj_negBit h1 h2 hne).mono Finset.sdiff_subset Finset.sdiff_subset
      have hJ1Pos_sub : J₁Pos ⊆ posBitSet b S := by
        rw [← hS_biUnion, posBitSet_biUnion_eq]
        exact Finset.biUnion_mono fun k _ => (Mk k).jPos_sub
      have hJ1Neg_sub : J₁Neg ⊆ negBitSet b S := by
        rw [← hS_biUnion, negBitSet_biUnion_eq]
        exact Finset.biUnion_mono fun k _ => (Mk k).jNeg_sub
      have hposRem_sub : posRem ⊆ posBitSet b S := by
        rw [← hS_biUnion, posBitSet_biUnion_eq]
        exact Finset.biUnion_mono fun k _ => Finset.sdiff_subset
      have hnegRem_sub : negRem ⊆ negBitSet b S := by
        rw [← hS_biUnion, negBitSet_biUnion_eq]
        exact Finset.biUnion_mono fun k _ => Finset.sdiff_subset
      have hdisj_J1_posRem : Disjoint J₁Pos posRem :=
        Finset.disjoint_left.mpr fun p hp1 hp2 => by
          rcases Finset.mem_biUnion.mp hp1 with ⟨k₁, _, hk1⟩
          rcases Finset.mem_biUnion.mp hp2 with ⟨k₂, _, hk2⟩
          by_cases heq : k₁ = k₂
          · subst heq; exact (Finset.mem_sdiff.mp hk2).2 hk1
          · exact Finset.disjoint_left.mp (hdisj_posBit (Finset.mem_univ k₁) (Finset.mem_univ k₂) heq)
              ((Mk k₁).jPos_sub hk1) (Finset.sdiff_subset hk2)
      have hdisj_J1_negRem : Disjoint J₁Neg negRem :=
        Finset.disjoint_left.mpr fun p hn1 hn2 => by
          rcases Finset.mem_biUnion.mp hn1 with ⟨k₁, _, hk1⟩
          rcases Finset.mem_biUnion.mp hn2 with ⟨k₂, _, hk2⟩
          by_cases heq : k₁ = k₂
          · subst heq; exact (Finset.mem_sdiff.mp hk2).2 hk1
          · exact Finset.disjoint_left.mp (hdisj_negBit (Finset.mem_univ k₁) (Finset.mem_univ k₂) heq)
              ((Mk k₁).jNeg_sub hk1) (Finset.sdiff_subset hk2)
      have hpos_union_all : J₁Pos ∪ posRem = posBitSet b S := by
        rw [← hS_biUnion, posBitSet_biUnion_eq]
        ext p
        simp only [J₁Pos, posRem, posSurp, Finset.mem_union, Finset.mem_biUnion, Finset.mem_sdiff]
        constructor
        · rintro (⟨k, hk, hmem⟩ | ⟨k, hk, hmem, _⟩)
          · exact ⟨k, hk, (Mk k).jPos_sub hmem⟩
          · exact ⟨k, hk, hmem⟩
        · rintro ⟨k, hk, hmem⟩
          by_cases hjm : p ∈ (Mk k).jPos
          · exact Or.inl ⟨k, hk, hjm⟩
          · exact Or.inr ⟨k, hk, hmem, hjm⟩
      have hneg_union_all : J₁Neg ∪ negRem = negBitSet b S := by
        rw [← hS_biUnion, negBitSet_biUnion_eq]
        ext p
        simp only [J₁Neg, negRem, negSurp, Finset.mem_union, Finset.mem_biUnion, Finset.mem_sdiff]
        constructor
        · rintro (⟨k, hk, hmem⟩ | ⟨k, hk, hmem, _⟩)
          · exact ⟨k, hk, (Mk k).jNeg_sub hmem⟩
          · exact ⟨k, hk, hmem⟩
        · rintro ⟨k, hk, hmem⟩
          by_cases hjm : p ∈ (Mk k).jNeg
          · exact Or.inl ⟨k, hk, hjm⟩
          · exact Or.inr ⟨k, hk, hmem, hjm⟩
      have hcard_J1P : J₁Pos.card = ∑ k : Fin cs.length, (Mk k).jPos.card :=
        Finset.card_biUnion hdisj_jPos
      have hcard_J1N : J₁Neg.card = ∑ k : Fin cs.length, (Mk k).jNeg.card :=
        Finset.card_biUnion hdisj_jNeg
      have hcard_J1_eq : J₁Pos.card = J₁Neg.card := by
        rw [hcard_J1P, hcard_J1N]
        exact Finset.sum_congr rfl fun k _ => (Mk k).card_eq
      have hcard_posRem : posRem.card = ∑ k : Fin cs.length, (posSurp k).card :=
        Finset.card_biUnion hdisj_posSurp
      have hcard_negRem : negRem.card = ∑ k : Fin cs.length, (negSurp k).card :=
        Finset.card_biUnion hdisj_negSurp
      have hcard_pos_sum : J₁Pos.card + posRem.card = genPosBits b S := by
        rw [← Finset.card_union_of_disjoint hdisj_J1_posRem, hpos_union_all, card_posBitSet]
      have hcard_neg_sum : J₁Neg.card + negRem.card = genNegBits b S := by
        rw [← Finset.card_union_of_disjoint hdisj_J1_negRem, hneg_union_all, card_negBitSet]
      have hrem_tot : posRem.card + negRem.card =
          (cs.map fun c => (c.natSumVal b).natAbs).sum := by
        have hch_abs : ∀ k : Fin cs.length,
            (posSurp k).card + (negSurp k).card = (cs[k].natSumVal b).natAbs := fun k => by
          rw [WTree.natSumVal_eq_signedWeight b
            (hV_ch.2.1 cs[k] (List.getElem_mem k.isLt)).1]
          exact (validMatch_cards (Mk k)).2.2.1
        rw [hcard_posRem, hcard_negRem, ← Finset.sum_add_distrib]
        simp_rw [hch_abs]
        exact list_sum_fin_getElem cs fun c => (c.natSumVal b).natAbs
      have hrem_diff : (posRem.card : ℤ) - (negRem.card : ℤ) = genSignedWeight b S := by
        rw [genSignedWeight_eq_sub b S]
        omega
      let m : Nat := min posRem.card negRem.card
      obtain ⟨J₂Pos, hJ2P_sub, hJ2P_card⟩ :=
        Finset.exists_subset_card_eq (Nat.min_le_left posRem.card negRem.card)
      obtain ⟨J₂Neg, hJ2N_sub, hJ2N_card⟩ :=
        Finset.exists_subset_card_eq (Nat.min_le_right posRem.card negRem.card)
      have he_eq_card : Fintype.card ↥J₂Pos = Fintype.card ↥J₂Neg := by
        simp [Fintype.card_coe, hJ2P_card, hJ2N_card]
      let e : ↥J₂Pos ≃ ↥J₂Neg := Fintype.equivOfCardEq he_eq_card
      have hdisj_J1_J2P : Disjoint J₁Pos J₂Pos :=
        Finset.disjoint_of_subset_right hJ2P_sub hdisj_J1_posRem
      have hdisj_J1_J2N : Disjoint J₁Neg J₂Neg :=
        Finset.disjoint_of_subset_right hJ2N_sub hdisj_J1_negRem
      let π_u : AllBit b → AllBit b := fun x =>
        if h1 : ∃ k : Fin cs.length, x ∈ (Mk k).jPos then (Mk (Classical.choose h1)).π x
        else if h2 : x ∈ J₂Pos then (e ⟨x, h2⟩).1
        else x
      let πInv_u : AllBit b → AllBit b := fun y =>
        if h1 : ∃ k : Fin cs.length, y ∈ (Mk k).jNeg then (Mk (Classical.choose h1)).πInv y
        else if h2 : y ∈ J₂Neg then (e.symm ⟨y, h2⟩).1
        else y
      let M_u : ValidMatch b S :=
        { jPos := J₁Pos ∪ J₂Pos
          jNeg := J₁Neg ∪ J₂Neg
          π := π_u
          πInv := πInv_u
          jPos_sub := Finset.union_subset hJ1Pos_sub (hJ2P_sub.trans hposRem_sub)
          jNeg_sub := Finset.union_subset hJ1Neg_sub (hJ2N_sub.trans hnegRem_sub)
          map_pos := fun x hx => by
            rcases Finset.mem_union.mp hx with hx1 | hx2
            · obtain ⟨k, _, hxk⟩ := Finset.mem_biUnion.mp hx1
              have hex_p : ∃ k' : Fin cs.length, x ∈ (Mk k').jPos := ⟨k, hxk⟩
              let k' := Classical.choose hex_p
              have hxk' : x ∈ (Mk k').jPos := Classical.choose_spec hex_p
              have hy_jn' : (Mk k').π x ∈ (Mk k').jNeg := ((Mk k').map_pos x hxk').1
              have hy_pi' : (Mk k').πInv ((Mk k').π x) = x := ((Mk k').map_pos x hxk').2
              have hπx : π_u x = (Mk k').π x := by dsimp only [π_u]; split_ifs; rfl
              have hex_n : ∃ k'' : Fin cs.length, (Mk k').π x ∈ (Mk k'').jNeg := ⟨k', hy_jn'⟩
              let k'' := Classical.choose hex_n
              have hy_jn'' : (Mk k').π x ∈ (Mk k'').jNeg := Classical.choose_spec hex_n
              have hk_eq : k'' = k' := by
                by_contra hne
                exact Finset.disjoint_left.mp
                  (hdisj_jNeg (Finset.mem_univ k'') (Finset.mem_univ k') hne) hy_jn'' hy_jn'
              have hπinv_y : πInv_u ((Mk k').π x) = (Mk k'').πInv ((Mk k').π x) := by
                dsimp only [πInv_u]; split_ifs; rfl
              refine ⟨Finset.mem_union_left _ (by
                rw [hπx]; exact Finset.mem_biUnion.mpr ⟨k', Finset.mem_univ _, hy_jn'⟩), ?_⟩
              rw [hπx, hπinv_y, hk_eq, hy_pi']
            · have hno_p : ¬ ∃ k : Fin cs.length, x ∈ (Mk k).jPos := fun ⟨k, hk⟩ =>
                Finset.disjoint_left.mp hdisj_J1_J2P (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hk⟩) hx2
              have hπx : π_u x = (e ⟨x, hx2⟩).1 := by
                dsimp only [π_u]; simp only [hno_p, hx2, ↓reduceDIte]
              have hy_mem : (e ⟨x, hx2⟩).1 ∈ J₂Neg := (e ⟨x, hx2⟩).2
              have hno_n : ¬ ∃ k : Fin cs.length, (e ⟨x, hx2⟩).1 ∈ (Mk k).jNeg := fun ⟨k, hk⟩ =>
                Finset.disjoint_left.mp hdisj_J1_J2N
                  (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hk⟩) hy_mem
              refine ⟨Finset.mem_union_right _ (by rw [hπx]; exact hy_mem), ?_⟩
              rw [hπx]
              dsimp only [πInv_u]
              simp only [hno_n, hy_mem, ↓reduceDIte]
              exact congrArg Subtype.val (e.symm_apply_apply ⟨x, hx2⟩)
          map_neg := fun y hy => by
            rcases Finset.mem_union.mp hy with hy1 | hy2
            · obtain ⟨k, _, hyk⟩ := Finset.mem_biUnion.mp hy1
              have hex_n : ∃ k' : Fin cs.length, y ∈ (Mk k').jNeg := ⟨k, hyk⟩
              let k' := Classical.choose hex_n
              have hyk' : y ∈ (Mk k').jNeg := Classical.choose_spec hex_n
              have hx_jp' : (Mk k').πInv y ∈ (Mk k').jPos := ((Mk k').map_neg y hyk').1
              have hx_pi' : (Mk k').π ((Mk k').πInv y) = y := ((Mk k').map_neg y hyk').2
              have hπinvy : πInv_u y = (Mk k').πInv y := by dsimp only [πInv_u]; split_ifs; rfl
              have hex_p : ∃ k'' : Fin cs.length, (Mk k').πInv y ∈ (Mk k'').jPos := ⟨k', hx_jp'⟩
              let k'' := Classical.choose hex_p
              have hx_jp'' : (Mk k').πInv y ∈ (Mk k'').jPos := Classical.choose_spec hex_p
              have hk_eq : k'' = k' := by
                by_contra hne
                exact Finset.disjoint_left.mp
                  (hdisj_jPos (Finset.mem_univ k'') (Finset.mem_univ k') hne) hx_jp'' hx_jp'
              have hπx : π_u ((Mk k').πInv y) = (Mk k'').π ((Mk k').πInv y) := by
                dsimp only [π_u]; split_ifs; rfl
              refine ⟨Finset.mem_union_left _ (by
                rw [hπinvy]; exact Finset.mem_biUnion.mpr ⟨k', Finset.mem_univ _, hx_jp'⟩), ?_⟩
              rw [hπinvy, hπx, hk_eq, hx_pi']
            · have hno_n : ¬ ∃ k : Fin cs.length, y ∈ (Mk k).jNeg := fun ⟨k, hk⟩ =>
                Finset.disjoint_left.mp hdisj_J1_J2N (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hk⟩) hy2
              have hπinvy : πInv_u y = (e.symm ⟨y, hy2⟩).1 := by
                dsimp only [πInv_u]; simp only [hno_n, hy2, ↓reduceDIte]
              have hx_mem : (e.symm ⟨y, hy2⟩).1 ∈ J₂Pos := (e.symm ⟨y, hy2⟩).2
              have hno_p : ¬ ∃ k : Fin cs.length, (e.symm ⟨y, hy2⟩).1 ∈ (Mk k).jPos := fun ⟨k, hk⟩ =>
                Finset.disjoint_left.mp hdisj_J1_J2P
                  (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hk⟩) hx_mem
              refine ⟨Finset.mem_union_right _ (by rw [hπinvy]; exact hx_mem), ?_⟩
              rw [hπinvy]
              dsimp only [π_u]
              simp only [hno_p, hx_mem, ↓reduceDIte]
              exact congrArg Subtype.val (e.apply_symm_apply ⟨y, hy2⟩)
          saturate_pos := fun hle => by
            refine Finset.eq_of_subset_of_card_le (Finset.union_subset hJ1Neg_sub (hJ2N_sub.trans hnegRem_sub)) ?_
            rw [card_negBitSet, Finset.card_union_of_disjoint hdisj_J1_J2N, hJ2N_card]
            omega
          saturate_neg := fun hle => by
            refine Finset.eq_of_subset_of_card_le (Finset.union_subset hJ1Pos_sub (hJ2P_sub.trans hposRem_sub)) ?_
            rw [card_posBitSet, Finset.card_union_of_disjoint hdisj_J1_J2P, hJ2P_card]
            omega }
      refine ⟨M_u, fun τ => ?_⟩
      let τSub : (↥J₂Pos → Bool) → AllBit b → Bool := fun σ z =>
        if h1 : z ∈ J₂Pos then σ ⟨z, h1⟩
        else if h2 : z ∈ J₂Neg then σ (e.symm ⟨z, h2⟩)
        else τ z
      let F_ch : (↥J₂Pos → Bool) → (k : Fin cs.length) → GenFormula F b :=
        fun σ k => Classical.choose (hMk_spec k (τSub σ))
      have hF_ch : ∀ σ k,
          (F_ch σ k).WellFormed ∧
          (F_ch σ k).blockSet = cs[k].leafSet ∧
          (F_ch σ k).prodDepth ≤ cs[k].depth ∧
          (F_ch σ k).leafCount ≤ cs[k].leafSet.card * 2 ^ (cs[k].natPathBias b / 2) ∧
          (F_ch σ k).eval = matchPoly F b cs[k].leafSet (Mk k) (τSub σ) :=
        fun σ k => Classical.choose_spec (hMk_spec k (τSub σ))
      let σList : List (↥J₂Pos → Bool) := (Finset.univ : Finset (↥J₂Pos → Bool)).toList
      let mkTerm : (↥J₂Pos → Bool) → GenFormula F b :=
        fun σ => .prod S (List.ofFn fun k : Fin cs.length => F_ch σ k)
      let Fml : GenFormula F b := .sum S (σList.map mkTerm)
      have hmk_wf : ∀ σ, (mkTerm σ).WellFormed := fun σ => by
        rw [GenFormula.wellFormed_prod]
        refine ⟨?_, ?_, ?_⟩
        · intro f hf
          rcases List.mem_ofFn.mp hf with ⟨k, rfl⟩
          exact ⟨(hF_ch σ k).1, by
            rw [(hF_ch σ k).2.1]
            exact (hV_ch.2.1 cs[k] (List.getElem_mem k.isLt)).2⟩
        · rw [List.pairwise_iff_getElem]
          intro i j hi hj hij
          simp only [List.length_ofFn] at hi hj
          simp only [List.getElem_ofFn, (hF_ch σ _).2.1]
          exact hdisj_sub (Finset.mem_univ ⟨i, hi⟩) (Finset.mem_univ ⟨j, hj⟩)
            (fun heq => by have := congrArg Fin.val heq; simp at this; omega)
        · have hfold_eq : ∀ (l : List (WTree (Fin d)))
              (f : Fin l.length → GenFormula F b)
              (hf : ∀ k : Fin l.length, (f k).blockSet = l[k].leafSet),
              (List.ofFn f).foldr (fun x acc => x.blockSet ∪ acc) ∅ =
                l.foldr (fun c acc => c.leafSet ∪ acc) ∅ := fun l => by
            induction l with
            | nil => intro _ _; simp
            | cons a as iha =>
                intro f hf
                simp only [List.ofFn_succ, List.foldr_cons]
                rw [hf 0]
                congr 1
                exact iha (fun k => f k.succ) (fun k => hf k.succ)
          exact (hfold_eq cs (fun k => F_ch σ k) (fun k => (hF_ch σ k).2.1)).trans hV_ch.2.2.2
      have hF_wf : Fml.WellFormed := by
        rw [GenFormula.wellFormed_sum]
        intro t ht
        rcases List.mem_map.mp ht with ⟨σ, _, rfl⟩
        exact ⟨hmk_wf σ, rfl⟩
      have hF_pd : Fml.prodDepth ≤ (WTree.node cs).depth := by
        rw [GenFormula.prodDepth_sum, WTree.depth_node]
        refine listMax_le_iff.mpr fun x hx => ?_
        rcases List.mem_map.mp hx with ⟨t, ht, rfl⟩
        rcases List.mem_map.mp ht with ⟨σ, _, rfl⟩
        simp only [mkTerm, GenFormula.prodDepth_prod]
        have hch_max : listMax ((List.ofFn fun k : Fin cs.length => F_ch σ k).map
            GenFormula.prodDepth) ≤ listMax (cs.map WTree.depth) := by
          refine listMax_le_iff.mpr fun y hy => ?_
          rcases List.mem_map.mp hy with ⟨f, hf, rfl⟩
          rcases List.mem_ofFn.mp hf with ⟨k, rfl⟩
          exact (hF_ch σ k).2.2.1.trans
            (le_listMax (List.mem_map.mpr ⟨cs[k], List.getElem_mem k.isLt, rfl⟩))
        omega
      have hF_lc : Fml.leafCount ≤ S.card * 2 ^ ((WTree.node cs).natPathBias b / 2) := by
        have hterm_lc : ∀ σ, (mkTerm σ).leafCount ≤
            S.card * 2 ^ (listMax (cs.map (WTree.natPathBias b)) / 2) := fun σ => by
          simp only [mkTerm, GenFormula.leafCount_prod, List.map_ofFn, List.sum_ofFn,
            Function.comp_def]
          have hsum_le : ∑ k : Fin cs.length, (F_ch σ k).leafCount ≤
              ∑ k : Fin cs.length,
                cs[k].leafSet.card * 2 ^ (listMax (cs.map (WTree.natPathBias b)) / 2) := by
            refine Finset.sum_le_sum fun k _ => ?_
            refine (hF_ch σ k).2.2.2.1.trans (Nat.mul_le_mul_left _ ?_)
            refine Nat.pow_le_pow_right (by norm_num) (Nat.div_le_div_right ?_)
            exact le_listMax (List.mem_map.mpr ⟨cs[k], List.getElem_mem k.isLt, rfl⟩)
          have hS_card : ∑ k : Fin cs.length, cs[k].leafSet.card = S.card := by
            rw [← hS_biUnion, Finset.card_biUnion hdisj_sub]
          rw [← Finset.sum_mul, hS_card] at hsum_le
          exact hsum_le
        have hσ_len : σList.length = 2 ^ m := by
          simp [σList, hJ2P_card]
          rfl
        have hF_sum : Fml.leafCount ≤ 2 ^ m * (S.card * 2 ^ (listMax (cs.map (WTree.natPathBias b)) / 2)) := by
          simp only [Fml, GenFormula.leafCount_sum, List.map_map, Function.comp_def]
          calc (σList.map fun x => (mkTerm x).leafCount).sum
              ≤ σList.length * (S.card * 2 ^ (listMax (cs.map (WTree.natPathBias b)) / 2)) := by
                  clear hF_wf hF_pd
                  induction σList with
                  | nil => simp
                  | cons a as iha =>
                      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
                      have hle := hterm_lc a
                      omega
            _ = 2 ^ m * (S.card * 2 ^ (listMax (cs.map (WTree.natPathBias b)) / 2)) := by
                rw [hσ_len]
        have hexp_div : listMax (cs.map (WTree.natPathBias b)) / 2 + m ≤
            (WTree.node cs).natPathBias b / 2 := by
          have hsum_eq : (cs.map (WTree.natSumVal b)).sum = genSignedWeight b S := by
            rw [← WTree.natSumVal_node]
            exact WTree.natSumVal_eq_signedWeight b hV
          rw [WTree.natPathBias_node, hsum_eq]
          dsimp only [m]
          omega
        calc Fml.leafCount
            ≤ 2 ^ m * (S.card * 2 ^ (listMax (cs.map (WTree.natPathBias b)) / 2)) := hF_sum
          _ = S.card * 2 ^ (listMax (cs.map (WTree.natPathBias b)) / 2 + m) := by
              rw [pow_add]; ring
          _ ≤ S.card * 2 ^ ((WTree.node cs).natPathBias b / 2) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hexp_div)
      have hMu_π_jPos : ∀ k : Fin cs.length, ∀ x ∈ (Mk k).jPos, M_u.π x = (Mk k).π x := by
        intro k x hxk
        have hex_p : ∃ k' : Fin cs.length, x ∈ (Mk k').jPos := ⟨k, hxk⟩
        let k' := Classical.choose hex_p
        have hxk' : x ∈ (Mk k').jPos := Classical.choose_spec hex_p
        have hk_eq : k' = k := by
          by_contra hne
          exact Finset.disjoint_left.mp
            (hdisj_jPos (Finset.mem_univ k') (Finset.mem_univ k) hne) hxk' hxk
        have h1 : M_u.π x = (Mk k').π x := by dsimp only [M_u, π_u]; split_ifs; rfl
        rw [h1, hk_eq]
      have hMu_π_j2Pos : ∀ (x : AllBit b) (hx : x ∈ J₂Pos), M_u.π x = (e ⟨x, hx⟩).1 := by
        intro x hx
        have hno_p : ¬ ∃ k : Fin cs.length, x ∈ (Mk k).jPos := fun ⟨k, hk⟩ =>
          Finset.disjoint_left.mp hdisj_J1_J2P (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hk⟩) hx
        dsimp only [M_u, π_u]
        simp only [hno_p, hx, ↓reduceDIte]
      have hF_ev : Fml.eval = matchPoly F b S M_u τ :=
        lst22_claim15_node_eval F b (fun k => cs[k].leafSet) hdisj_sub hS_biUnion Mk
          posRem negRem J₂Pos J₂Neg rfl rfl hposRem_sub hnegRem_sub hJ2P_sub hJ2N_sub e M_u τ
          rfl rfl hdisj_J1_posRem hdisj_J1_negRem hpos_union_all hneg_union_all
          hMu_π_jPos hMu_π_j2Pos F_ch (fun σ k => (hF_ch σ k).2.2.2.2)
      exact ⟨Fml, hF_wf, rfl, hF_pd, hF_lc, hF_ev⟩

/-! ## Section 2: `Lemma 14` & Pure-`ℚ` Dyadic `Theorem 3` Part 2 -/

/-- **`Lemma 14` (Generalized Dyadic Space `GenWordVar b`):**
Given any `ValidCanonicalTreeOn hd Finset.univ Δ Tstar`, there exists a well-formed `GenFormula F b`
of product-depth `≤ Δ` and `leafCount ≤ d * 2 ^ (Tstar.natPathBias b / 2)` whose partial-derivative
matrix `genImbalPDMatrix F b Finset.univ Fml.eval` achieves full rank
`2 ^ min (genPosBits b Finset.univ) (genNegBits b Finset.univ)`. -/
theorem lst22_lemma14_genWordVar_full_rank (F : Type) [Field F] {d Δ : Nat} (hd : 0 < d)
    (b : Fin d → ℤ) {Tstar : WTree (Fin d)} (hVT : ValidCanonicalTreeOn hd Finset.univ Δ Tstar) :
    ∃ Fml : GenFormula F b,
      Fml.WellFormed ∧
      Fml.blockSet = Finset.univ ∧
      Fml.prodDepth ≤ Δ ∧
      Fml.leafCount ≤ d * 2 ^ (Tstar.natPathBias b / 2) ∧
      (genImbalPDMatrix F b Finset.univ Fml.eval).rank =
        2 ^ min (genPosBits b Finset.univ) (genNegBits b Finset.univ) := by
  obtain ⟨M, hM⟩ := lst22_claim15_matchPoly_genFormula F b hVT.1 hVT.2.1
  obtain ⟨Fml, hwf, hbs, hpd, hlc, hev⟩ := hM (fun _ => false)
  refine ⟨Fml, hwf, hbs, hpd.trans hVT.2.2.2, by simpa using hlc, ?_⟩
  rw [hev, matchPoly_genImbalPDMatrix_rank]
  by_cases hpn : genNegBits b Finset.univ ≤ genPosBits b Finset.univ
  · rw [min_eq_right hpn, min_eq_right (Nat.pow_le_pow_right (by omega) hpn)]
  · have hnp : genPosBits b Finset.univ ≤ genNegBits b Finset.univ := by omega
    rw [min_eq_left hnp, min_eq_left (Nat.pow_le_pow_right (by omega) hnp)]

private theorem WTree.natPathBias_two_mul {d : Nat} (w : WordSig d) :
    ∀ T : WTree (Fin d), T.natPathBias (fun i => 2 * w i) = 2 * T.natPathBias w
  | .leaf _ => by simp
  | .node cs => by
      have hsum : ∀ c : WTree (Fin d), c.natSumVal (fun i => 2 * w i) = 2 * c.natSumVal w := by
        intro c
        induction c using WTree.ind with
        | leaf i => simp
        | node sub ih =>
            simp only [WTree.natSumVal_node]
            have hm : List.map (WTree.natSumVal fun i => 2 * w i) sub =
                List.map (fun x => 2 * x.natSumVal w) sub := List.map_congr_left ih
            rw [hm]
            clear ih hm
            induction sub with
            | nil => simp
            | cons a as iha => simp only [List.map_cons, List.sum_cons, iha]; ring
      rw [WTree.natPathBias_node, WTree.natPathBias_node]
      have hpb_map : (cs.map (WTree.natPathBias fun i => 2 * w i)) =
          (cs.map (WTree.natPathBias w)).map (2 * ·) := by
        rw [List.map_map]
        exact List.map_congr_left fun c _ => WTree.natPathBias_two_mul w c
      have hmax_mul : ∀ l : List Nat, listMax (l.map (2 * ·)) = 2 * listMax l := fun l => by
        induction l with
        | nil => simp [listMax]
        | cons a as iha => simp only [List.map_cons, listMax, iha]; omega
      have hsum_abs : (cs.map fun c => (c.natSumVal fun i => 2 * w i).natAbs).sum =
          2 * (cs.map fun c => (c.natSumVal w).natAbs).sum := by
        have hm : List.map (fun c => (c.natSumVal fun i => 2 * w i).natAbs) cs =
            List.map (fun c => 2 * (c.natSumVal w).natAbs) cs :=
          List.map_congr_left fun c _ => by rw [hsum c]; simp [Int.natAbs_mul]
        rw [hm]
        clear hm hpb_map
        induction cs with
        | nil => simp
        | cons a as iha => simp only [List.map_cons, List.sum_cons, iha]; ring
      have htot_abs : (cs.map (WTree.natSumVal fun i => 2 * w i)).sum.natAbs =
          2 * (cs.map (WTree.natSumVal w)).sum.natAbs := by
        have hm : (cs.map (WTree.natSumVal fun i => 2 * w i)).sum =
            2 * (cs.map (WTree.natSumVal w)).sum := by
          simpa [WTree.natSumVal_node] using hsum (.node cs)
        rw [hm]; simp [Int.natAbs_mul]
      rw [hpb_map, hmax_mul, hsum_abs, htot_abs]
      have hle_sum : (cs.map (WTree.natSumVal w)).sum.natAbs ≤
          (cs.map fun c => (c.natSumVal w).natAbs).sum := by
        clear hpb_map hsum_abs htot_abs hsum
        induction cs with
        | nil => simp
        | cons a as iha =>
            simp only [List.map_cons, List.sum_cons]
            exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left iha _)
      omega

/-- **`Lemma 14` (Standard `WordVar w` Specialization):**
For every `IsNonzeroWord w` and `ValidCanonicalTreeOn hd Finset.univ Δ Tstar`, there exists a
well-formed `SetMultilinFormula F w` of product-depth `≤ Δ` and
`leafCount ≤ d * 2 ^ Tstar.natPathBias w` attaining exact full relative rank
`evalImbalancedRelRank F w Finset.univ Fml.eval = (1 / 2 : ℚ) ^ (signedWeight w Finset.univ).natAbs`. -/
theorem lst22_lemma14_wordVar_full_rank (F : Type) [Field F] {d Δ : Nat} (hd : 0 < d)
    (w : WordSig d) (hw : IsNonzeroWord w)
    {Tstar : WTree (Fin d)} (hVT : ValidCanonicalTreeOn hd Finset.univ Δ Tstar) :
    ∃ Fml : SetMultilinFormula F w,
      Fml.WellFormed ∧
      Fml.blockSet = Finset.univ ∧
      Fml.prodDepth ≤ Δ ∧
      Fml.leafCount ≤ d * 2 ^ Tstar.natPathBias w ∧
      evalImbalancedRelRank F w Finset.univ Fml.eval =
        (1 / 2 : ℚ) ^ (signedWeight w Finset.univ).natAbs := by
  let b : Fin d → ℤ := fun i => 2 * w i
  have hle : ∀ i : Fin d, (b i).natAbs ≤ 2 * (w i).natAbs := fun i => by
    simp [b, Int.natAbs_mul]
  have hpos : ∀ i : Fin d, 0 < b i → 0 < w i := fun i h => by simp only [b] at h; omega
  have hneg : ∀ i : Fin d, b i < 0 → w i < 0 := fun i h => by simp only [b] at h; omega
  obtain ⟨Gml, hG_wf, hG_bs, hG_pd, hG_lc, hG_rk⟩ :=
    lst22_lemma14_genWordVar_full_rank F hd b hVT
  let Fml : SetMultilinFormula F w := Gml.toSetMultilin hle
  have hF_wf := Gml.toSetMultilin_wellFormed hle hG_wf
  have hF_bs := (Gml.toSetMultilin_blockSet hle).trans hG_bs
  have hF_pd := (Gml.toSetMultilin_prodDepth hle).symm ▸ hG_pd
  have hpb_eq : Tstar.natPathBias b = 2 * Tstar.natPathBias w := WTree.natPathBias_two_mul w Tstar
  have hF_lc : Fml.leafCount ≤ d * 2 ^ Tstar.natPathBias w := by
    rw [GenFormula.toSetMultilin_leafCount]
    simpa [hpb_eq] using hG_lc
  have hpos_bits : genPosBits b Finset.univ = 2 * posWeight w Finset.univ := by
    unfold genPosBits posWeight genPosIndices posIndices
    have hf : Finset.univ.filter (fun i => 0 < b i) = Finset.univ.filter (fun i => 0 < w i) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, b]; constructor <;> omega
    rw [hf, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by simp [b, Int.natAbs_mul]
  have hneg_bits : genNegBits b Finset.univ = 2 * negWeight w Finset.univ := by
    unfold genNegBits negWeight genNegIndices negIndices
    have hf : Finset.univ.filter (fun i => b i < 0) = Finset.univ.filter (fun i => w i < 0) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, b]; constructor <;> omega
    rw [hf, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by simp [b, Int.natAbs_mul]
  have hrk_lb : 2 ^ (2 * min (posWeight w Finset.univ) (negWeight w Finset.univ)) ≤
      (imbalPDMatrix w Finset.univ Fml.eval).rank := by
    have hsub := genImbalPDMatrix_rank_le_imbalPDMatrix F (S := Finset.univ) hw hle hpos hneg Gml.eval
    rw [← Gml.toSetMultilin_eval hle] at hsub
    rw [hG_rk, hpos_bits, hneg_bits] at hsub
    have hmin : min (2 * posWeight w Finset.univ) (2 * negWeight w Finset.univ) =
        2 * min (posWeight w Finset.univ) (negWeight w Finset.univ) := by omega
    rwa [hmin] at hsub
  have hrel_ub := evalImbalancedRelRank_le_imbalance F hw Finset.univ Fml.eval
  have htot := totalAbsWeight_eq_pos_add_neg hw Finset.univ
  have hsgn := signedWeight_eq_pos_sub_neg hw Finset.univ
  have hexp : 2 * min (posWeight w Finset.univ) (negWeight w Finset.univ) +
      (signedWeight w Finset.univ).natAbs = totalAbsWeight w Finset.univ := by
    rw [htot, hsgn]; omega
  have hrel_lb : (1 / 2 : ℚ) ^ (signedWeight w Finset.univ).natAbs ≤
      evalImbalancedRelRank F w Finset.univ Fml.eval := by
    unfold evalImbalancedRelRank
    have hpos_den : (0 : ℚ) < (2 : ℚ) ^ totalAbsWeight w Finset.univ := by positivity
    rw [le_div_iff₀ hpos_den]
    have hmul : (1 / 2 : ℚ) ^ (signedWeight w Finset.univ).natAbs *
        (2 : ℚ) ^ totalAbsWeight w Finset.univ =
        (2 : ℚ) ^ (2 * min (posWeight w Finset.univ) (negWeight w Finset.univ)) := by
      rw [← hexp, pow_add]
      have h1 : (1 / 2 : ℚ) ^ (signedWeight w Finset.univ).natAbs *
          (2 : ℚ) ^ (signedWeight w Finset.univ).natAbs = 1 := by
        rw [← mul_pow]; norm_num
      calc (1 / 2 : ℚ) ^ (signedWeight w Finset.univ).natAbs *
            ((2 : ℚ) ^ (2 * min (posWeight w Finset.univ) (negWeight w Finset.univ)) *
              (2 : ℚ) ^ (signedWeight w Finset.univ).natAbs)
          = (2 : ℚ) ^ (2 * min (posWeight w Finset.univ) (negWeight w Finset.univ)) *
              ((1 / 2 : ℚ) ^ (signedWeight w Finset.univ).natAbs *
                (2 : ℚ) ^ (signedWeight w Finset.univ).natAbs) := by ring
        _ = (2 : ℚ) ^ (2 * min (posWeight w Finset.univ) (negWeight w Finset.univ)) := by
            rw [h1, mul_one]
    rw [hmul]
    exact_mod_cast hrk_lb
  exact ⟨Fml, hF_wf, hF_bs, hF_pd, hF_lc, le_antisymm hrel_ub hrel_lb⟩

private theorem listMaxQ_scale {c : ℚ} (hc : 0 ≤ c) (l : List ℚ) :
    listMaxQ (l.map (c * ·)) = c * listMaxQ l := by
  induction l with
  | nil => simp [listMaxQ]
  | cons a as ih =>
      simp only [List.map_cons, listMaxQ, ih]
      exact (mul_max_of_nonneg a (listMaxQ as) hc).symm

private theorem WTree.sumVal_scale {ι : Type} (c : ℚ) (α : ι → ℚ) :
    ∀ T : WTree ι, T.sumVal (fun i => c * α i) = c * T.sumVal α
  | .leaf i => by simp
  | .node cs => by
      simp only [WTree.sumVal_node]
      have hm : cs.map (WTree.sumVal fun i => c * α i) = cs.map (fun v => c * v.sumVal α) :=
        List.map_congr_left fun v _ => WTree.sumVal_scale c α v
      rw [hm]
      clear hm
      induction cs with
      | nil => simp
      | cons a as ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private theorem WTree.pathBias_scale {ι : Type} {c : ℚ} (hc : 0 ≤ c) (α : ι → ℚ) :
    ∀ T : WTree ι, T.pathBias (fun i => c * α i) = c * T.pathBias α
  | .leaf _ => by simp [WTree.pathBias, listMaxQ]
  | .node cs => by
      rw [lst22_prop8_pathBias_eq, lst22_prop8_pathBias_eq]
      have hmap : cs.map (WTree.pathBias fun i => c * α i) =
          (cs.map (WTree.pathBias α)).map (c * ·) := by
        rw [List.map_map]
        exact List.map_congr_left fun v _ => WTree.pathBias_scale hc α v
      have hsum_abs : (cs.map fun v => |v.sumVal fun i => c * α i|).sum =
          c * (cs.map fun v => |v.sumVal α|).sum := by
        have hm : (cs.map fun v => |v.sumVal fun i => c * α i|) =
            cs.map fun v => c * |v.sumVal α| :=
          List.map_congr_left fun v _ => by rw [WTree.sumVal_scale, abs_mul, abs_of_nonneg hc]
        rw [hm]
        clear hm hmap
        induction cs with
        | nil => simp
        | cons a as ih => simp only [List.map_cons, List.sum_cons, ih]; ring
      have hroot : |(WTree.node cs).sumVal fun i => c * α i| = c * |(WTree.node cs).sumVal α| := by
        rw [WTree.sumVal_scale, abs_mul, abs_of_nonneg hc]
      rw [hmap, listMaxQ_scale hc, hsum_abs, hroot]
      ring

private theorem list_perm_getElem_cons_eraseIdx {α : Type} :
    ∀ (l : List α) {i : Nat} (hi : i < l.length), (l[i] :: l.eraseIdx i).Perm l
  | [], _, hi => absurd hi (by simp)
  | a :: as, 0, _ => by simp
  | a :: as, i + 1, hi => by
      simp only [List.getElem_cons_succ, List.eraseIdx_cons_succ]
      exact (List.Perm.swap _ _ _).trans
        (List.Perm.cons a (list_perm_getElem_cons_eraseIdx as (Nat.lt_of_succ_lt_succ hi)))

private theorem list_flatMap_perm {α β : Type} (f : α → List β) :
    ∀ {l₁ l₂ : List α}, l₁.Perm l₂ → (l₁.flatMap f).Perm (l₂.flatMap f)
  | _, _, .nil => .nil
  | _, _, .cons a h => by simpa only [List.flatMap_cons] using (list_flatMap_perm f h).append_left (f a)
  | _, _, .swap a b l => by
      simp only [List.flatMap_cons, ← List.append_assoc]
      exact List.Perm.append_right (l.flatMap f) List.perm_append_comm
  | _, _, .trans h1 h2 => (list_flatMap_perm f h1).trans (list_flatMap_perm f h2)

private theorem list_sum_map_flatMap {ι : Type} (g : ι → ℚ) :
    ∀ op : List (WTree ι),
      (op.map fun v => (v.leafList.map g).sum).sum = ((op.flatMap WTree.leafList).map g).sum
  | [] => by simp
  | a :: as => by
      simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append]
      rw [list_sum_map_flatMap g as]

private theorem list_flatMap_eq_flatten_map {α β : Type} (f : α → List β) (l : List α) :
    l.flatMap f = (l.map f).flatten := by
  induction l <;> simp [*]

private theorem WTree.internalOffpaths_leafList_perm {ι : Type} (T : WTree ι) :
    ∀ op : List (WTree ι), op ∈ T.internalOffpaths →
      (op.flatMap WTree.leafList).Perm T.leafList := by
  induction T using WTree.ind with
  | leaf _ => intro _ h; simp at h
  | node cs ih =>
      intro op hop
      rw [WTree.internalOffpaths_node, List.mem_cons] at hop
      rcases hop with rfl | hsub
      · simp [WTree.leafList_node, list_flatMap_eq_flatten_map]
      · rcases List.mem_flatMap.mp hsub with ⟨k, _, hmem⟩
        rcases List.mem_map.mp hmem with ⟨op', hop', rfl⟩
        have ih' := ih cs[k] (List.getElem_mem k.isLt) op' hop'
        have hperm := list_perm_getElem_cons_eraseIdx cs k.isLt
        rw [List.flatMap_append]
        have hcs_perm : (cs[k].leafList ++ ((cs.eraseIdx k.val).flatMap WTree.leafList)).Perm
            (WTree.node cs).leafList := by
          rw [WTree.leafList_node, ← list_flatMap_eq_flatten_map]
          simpa [List.flatMap_cons] using list_flatMap_perm WTree.leafList hperm
        exact (ih'.append_right _).trans hcs_perm

private theorem WTree.pathBias_perturbation_le {ι : Type} (α α' : ι → ℚ) (T : WTree ι) :
    T.pathBias α' ≤ T.pathBias α + 2 * (T.leafList.map fun i => |α' i - α i|).sum := by
  have hsum_diff : ∀ v : WTree ι,
      |v.sumVal α' - v.sumVal α| ≤ (v.leafList.map fun i => |α' i - α i|).sum := fun v => by
    rw [WTree.sumVal_eq_leafList_sum, WTree.sumVal_eq_leafList_sum]
    generalize v.leafList = ls
    induction ls with
    | nil => simp
    | cons a as ih =>
        simp only [List.map_cons, List.sum_cons]
        have h1 : α' a + (as.map α').sum - (α a + (as.map α).sum) =
            (α' a - α a) + ((as.map α').sum - (as.map α).sum) := by ring
        rw [h1]
        have htri := abs_add_le (α' a - α a) ((as.map α').sum - (as.map α).sum)
        linarith
  have hroot := hsum_diff T
  have hroot_abs : |T.sumVal α| - |T.sumVal α'| ≤
      (T.leafList.map fun i => |α' i - α i|).sum := by
    have := abs_sub_abs_le_abs_sub (T.sumVal α) (T.sumVal α')
    rw [abs_sub_comm] at this
    linarith
  cases T with
  | leaf i => simp [WTree.pathBias, listMaxQ]
  | node cs =>
      unfold WTree.pathBias
      have hdiff_nn : 0 ≤ (WTree.node cs).pathBias α +
          2 * ((WTree.node cs).leafList.map fun i => |α' i - α i|).sum := by
        have hpb := WTree.pathBias_nonneg α (.node cs)
        have hsum_nn : 0 ≤ ((WTree.node cs).leafList.map fun i => |α' i - α i|).sum := by
          clear hroot hroot_abs
          induction ((WTree.node cs).leafList) with
          | nil => simp
          | cons a as ih => simp only [List.map_cons, List.sum_cons]; exact add_nonneg (abs_nonneg _) ih
        linarith
      refine (listMaxQ_le_iff hdiff_nn).mpr ?_
      intro y hy
      rcases List.mem_map.mp hy with ⟨op, hop, rfl⟩
      have hop_perm := WTree.internalOffpaths_leafList_perm (.node cs) op hop
      have hop_diff : (op.map fun v => |v.sumVal α'|).sum - (op.map fun v => |v.sumVal α|).sum ≤
          ((WTree.node cs).leafList.map fun i => |α' i - α i|).sum := by
        have h1 : (op.map fun v => |v.sumVal α'|).sum - (op.map fun v => |v.sumVal α|).sum ≤
            (op.map fun v => (v.leafList.map fun i => |α' i - α i|).sum).sum := by
          clear hy hop hop_perm hroot hroot_abs hdiff_nn
          induction op with
          | nil => simp
          | cons v vs ih =>
              simp only [List.map_cons, List.sum_cons]
              have hv := hsum_diff v
              have hva : |v.sumVal α'| - |v.sumVal α| ≤ |v.sumVal α' - v.sumVal α| :=
                abs_sub_abs_le_abs_sub (v.sumVal α') (v.sumVal α)
              linarith
        have h2 : (op.map fun v => (v.leafList.map fun i => |α' i - α i|).sum).sum =
            ((WTree.node cs).leafList.map fun i => |α' i - α i|).sum := by
          rw [list_sum_map_flatMap]
          exact (hop_perm.map _).sum_eq
        linarith
      have hop_α_le : WTree.offpathBias α (.node cs) op ≤ (WTree.node cs).pathBias α := by
        unfold WTree.pathBias
        exact le_listMaxQ (List.mem_map.mpr ⟨op, hop, rfl⟩)
      unfold WTree.offpathBias at hop_α_le ⊢
      linarith

/-- Rounding helper preserving sign (`roundDownSign K x = sign(x) * ⌊2 K |x|⌋`). -/
def roundDownSign (K : ℚ) (x : ℚ) : ℤ :=
  if 0 ≤ x then (qFloor (2 * K * x) : ℤ) else -(qFloor (2 * K * (-x)) : ℤ)

/-- Positive-magnitude integer block weight `roundUpWord K x = sign(x) * max 1 ⌈K |x|⌉`. -/
def roundUpWord (K : ℚ) (x : ℚ) : ℤ :=
  if 0 ≤ x then ((max 1 (qCeil (K * x)) : Nat) : ℤ)
  else -((max 1 (qCeil (K * (-x))) : Nat) : ℤ)

/-- Nonzero dyadic integer bit-length `roundUpGen K x = sign(x) * max 1 ⌈2 K |x|⌉`. -/
def roundUpGen (K : ℚ) (x : ℚ) : ℤ :=
  if 0 ≤ x then ((max 1 (qCeil (2 * K * x)) : Nat) : ℤ)
  else -((max 1 (qCeil (2 * K * (-x))) : Nat) : ℤ)

/-- **`Theorem 3` Part 2 (Pure-`ℚ` Dyadic Space `GenWordVar (roundUpGen K ∘ α)`):**
For any `0 < d`, `1 ≤ Δ`, rational `1 ≤ K`, and `α : Fin d → ℚ`, setting
`b_hi i := roundUpGen K (α i)` (`|b_hi i| = max 1 ⌈2 K |α i|⌉`, nonzero everywhere) admits a
well-formed `GenFormula F b_hi` of product-depth `≤ Δ` and
`leafCount ≤ 3 ^ d * 2 ^ qFloor (K * treeBias Δ α)` achieving
`rank ≥ (1 / 2^d) * 2 ^ min (genPosBits b_hi univ) (genNegBits b_hi univ)`. -/
theorem lst22_theorem3_part2_genWordVar (F : Type) [Field F] {d Δ : Nat} (hd : 0 < d)
    (hΔ : 1 ≤ Δ) {K : ℚ} (hK : 1 ≤ K) (α : Fin d → ℚ) :
    let b_lo : Fin d → ℤ := fun i => roundDownSign K (α i)
    let b_hi : Fin d → ℤ := fun i => roundUpGen K (α i)
    ∃ Fml : GenFormula F b_lo,
      (∀ i : Fin d, b_hi i ≠ 0) ∧
      (∀ i : Fin d, (b_lo i).natAbs ≤ (b_hi i).natAbs ∧ (b_hi i).natAbs ≤ (b_lo i).natAbs + 1) ∧
      (∀ i : Fin d, (0 < b_lo i → 0 < b_hi i) ∧ (b_lo i < 0 → b_hi i < 0)) ∧
      Fml.WellFormed ∧
      Fml.blockSet = Finset.univ ∧
      Fml.prodDepth ≤ Δ ∧
      Fml.leafCount ≤ 3 ^ d * 2 ^ qFloor (K * treeBias Δ α) ∧
      (genImbalPDMatrix F b_lo Finset.univ Fml.eval).rank =
        2 ^ min (genPosBits b_lo Finset.univ) (genNegBits b_lo Finset.univ) ∧
      2 ^ min (genPosBits b_hi Finset.univ) (genNegBits b_hi Finset.univ) ≤
        2 ^ d * (genImbalPDMatrix F b_lo Finset.univ Fml.eval).rank := by
  dsimp only
  set b_lo : Fin d → ℤ := fun i => roundDownSign K (α i)
  set b_hi : Fin d → ℤ := fun i => roundUpGen K (α i)
  have hbhi_nz : ∀ i : Fin d, b_hi i ≠ 0 := fun i => by
    unfold b_hi roundUpGen
    split_ifs <;> omega
  have hb_rel : ∀ i : Fin d,
      (b_lo i).natAbs ≤ (b_hi i).natAbs ∧ (b_hi i).natAbs ≤ (b_lo i).natAbs + 1 := fun i => by
    unfold b_lo b_hi roundDownSign roundUpGen
    by_cases hi : 0 ≤ α i
    · rw [ite_eq_left hi, ite_eq_left hi]
      have hfc := qFloor_le_qCeil (show 0 ≤ 2 * K * α i by nlinarith)
      simp only [Int.natAbs_natCast]
      omega
    · rw [ite_eq_right hi, ite_eq_right hi]
      have hfc := qFloor_le_qCeil (show 0 ≤ 2 * K * (-α i) by nlinarith)
      simp only [Int.natAbs_neg, Int.natAbs_natCast]
      omega
  have hb_sign : ∀ i : Fin d, (0 < b_lo i → 0 < b_hi i) ∧ (b_lo i < 0 → b_hi i < 0) := fun i => by
    unfold b_lo b_hi roundDownSign roundUpGen
    by_cases hi : 0 ≤ α i
    · rw [ite_eq_left hi, ite_eq_left hi]; exact ⟨fun _ => by omega, fun h => by omega⟩
    · rw [ite_eq_right hi, ite_eq_right hi]; exact ⟨fun h => by omega, fun _ => by omega⟩
  obtain ⟨Tstar, hVT, hTB⟩ := exists_tree_eq_treeBias hd hΔ α
  obtain ⟨Fml, hwf, hbs, hpd, hlc, hrk⟩ := lst22_lemma14_genWordVar_full_rank F hd b_lo hVT
  let α' : Fin d → ℚ := fun i => (b_lo i : ℚ) / (2 * K)
  have hK_pos : (0 : ℚ) < K := by linarith
  have h2K_pos : (0 : ℚ) < 2 * K := by linarith
  have hα'_err : ∀ i : Fin d, |α' i - α i| ≤ 1 / (2 * K) := fun i => by
    have hnum_err : |(b_lo i : ℚ) - (2 * K) * α i| ≤ 1 := by
      unfold b_lo roundDownSign
      by_cases hi : 0 ≤ α i
      · rw [ite_eq_left hi]
        have h1 := qFloor_le (show 0 ≤ 2 * K * α i by nlinarith)
        have h2 := lt_qFloor_add_one (show 0 ≤ 2 * K * α i by nlinarith)
        rw [abs_le]
        push_cast
        constructor <;> linarith
      · rw [ite_eq_right hi]
        have h1 := qFloor_le (show 0 ≤ 2 * K * (-α i) by nlinarith)
        have h2 := lt_qFloor_add_one (show 0 ≤ 2 * K * (-α i) by nlinarith)
        rw [abs_le]
        push_cast
        constructor <;> linarith
    have hrewrite : α' i - α i = ((b_lo i : ℚ) - (2 * K) * α i) / (2 * K) := by
      dsimp only [α']
      field_simp [h2K_pos.ne']
    rw [hrewrite, abs_div, abs_of_pos h2K_pos]
    exact div_le_div_of_nonneg_right hnum_err h2K_pos.le
  have hpb_nat_cast : (Tstar.natPathBias b_lo : ℚ) = (2 * K) * Tstar.pathBias α' := by
    rw [WTree.natPathBias_cast, ← WTree.pathBias_scale h2K_pos.le α']
    congr 1
    ext i
    dsimp only [α']
    rw [mul_div_cancel₀ _ h2K_pos.ne']
  have hpb_bound : Tstar.natPathBias b_lo / 2 ≤ qFloor (K * treeBias Δ α) + d := by
    have hpert := WTree.pathBias_perturbation_le α α' Tstar
    have hsum_err : (Tstar.leafList.map fun i => |α' i - α i|).sum ≤ (d : ℚ) / (2 * K) := by
      have hll_eq : (Tstar.leafList.map fun i => |α' i - α i|).sum =
          ∑ i : Fin d, |α' i - α i| := by
        rw [← hVT.1.2.2, List.sum_toFinset _ hVT.1.2.1]
      rw [hll_eq]
      calc ∑ i : Fin d, |α' i - α i| ≤ ∑ _i : Fin d, (1 / (2 * K)) :=
            Finset.sum_le_sum fun i _ => hα'_err i
        _ = (d : ℚ) / (2 * K) := by simp [div_eq_mul_inv]
    have hpb' : Tstar.pathBias α' ≤ treeBias Δ α + (d : ℚ) / K := by
      rw [← hTB]
      have h2d : 2 * ((d : ℚ) / (2 * K)) = (d : ℚ) / K := by field_simp [hK_pos.ne']
      linarith
    have hnat_q : ((Tstar.natPathBias b_lo : Nat) : ℚ) ≤ 2 * (K * treeBias Δ α + (d : ℚ)) := by
      rw [hpb_nat_cast]
      have hmul := mul_le_mul_of_nonneg_left hpb' h2K_pos.le
      have hrhs : 2 * K * (treeBias Δ α + (d : ℚ) / K) = 2 * (K * treeBias Δ α + (d : ℚ)) := by
        field_simp [hK_pos.ne']
      linarith
    have hkr_nn : 0 ≤ K * treeBias Δ α := mul_nonneg hK_pos.le (treeBias_nonneg Δ α)
    have hfloor_lt := lt_qFloor_add_one hkr_nn
    have hlt_n : ((Tstar.natPathBias b_lo : Nat) : ℚ) <
        ((2 * (qFloor (K * treeBias Δ α) + d) + 2 : Nat) : ℚ) := by
      push_cast
      linarith
    have hlt : Tstar.natPathBias b_lo < 2 * (qFloor (K * treeBias Δ α) + d) + 2 := by
      exact_mod_cast hlt_n
    omega
  have hlc_final : Fml.leafCount ≤ 3 ^ d * 2 ^ qFloor (K * treeBias Δ α) := by
    calc Fml.leafCount ≤ d * 2 ^ (Tstar.natPathBias b_lo / 2) := hlc
      _ ≤ d * 2 ^ (qFloor (K * treeBias Δ α) + d) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hpb_bound)
      _ = (d * 2 ^ d) * 2 ^ qFloor (K * treeBias Δ α) := by rw [pow_add]; ring
      _ ≤ 3 ^ d * 2 ^ qFloor (K * treeBias Δ α) :=
          Nat.mul_le_mul_right _ (nat_mul_two_pow_le_three_pow d)
  have hpos_diff : genPosBits b_hi Finset.univ ≤ genPosBits b_lo Finset.univ + d := by
    unfold genPosBits genPosIndices
    calc ∑ i ∈ Finset.univ.filter (fun i => 0 < b_hi i), (b_hi i).natAbs
        ≤ ∑ i ∈ Finset.univ.filter (fun i => 0 < b_hi i), ((b_lo i).natAbs + 1) :=
          Finset.sum_le_sum fun i _ => (hb_rel i).2
      _ = (∑ i ∈ Finset.univ.filter (fun i => 0 < b_hi i), (b_lo i).natAbs) +
            (Finset.univ.filter (fun i => 0 < b_hi i)).card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ (∑ i ∈ Finset.univ.filter (fun i => 0 < b_lo i), (b_lo i).natAbs) + d := by
          refine Nat.add_le_add ?_ ((Finset.card_filter_le _ _).trans_eq (Fintype.card_fin d))
          have hsub : Finset.univ.filter (fun i => 0 < b_lo i) ⊆
              Finset.univ.filter (fun i => 0 < b_hi i) := fun i hi =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hb_sign i).1 (Finset.mem_filter.mp hi).2⟩
          have hzero : ∀ i ∈ Finset.univ.filter (fun i => 0 < b_hi i),
              i ∉ Finset.univ.filter (fun i => 0 < b_lo i) → (b_lo i).natAbs = 0 := fun i hi hnot => by
            have h1 : 0 < b_hi i := (Finset.mem_filter.mp hi).2
            have h2 : ¬ (0 < b_lo i) := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            have hneg_no : ¬ (b_lo i < 0) := fun h => by have := (hb_sign i).2 h; omega
            have : b_lo i = 0 := by omega
            simp [this]
          exact le_of_eq (Finset.sum_subset hsub hzero).symm
  have hneg_diff : genNegBits b_hi Finset.univ ≤ genNegBits b_lo Finset.univ + d := by
    unfold genNegBits genNegIndices
    calc ∑ i ∈ Finset.univ.filter (fun i => b_hi i < 0), (b_hi i).natAbs
        ≤ ∑ i ∈ Finset.univ.filter (fun i => b_hi i < 0), ((b_lo i).natAbs + 1) :=
          Finset.sum_le_sum fun i _ => (hb_rel i).2
      _ = (∑ i ∈ Finset.univ.filter (fun i => b_hi i < 0), (b_lo i).natAbs) +
            (Finset.univ.filter (fun i => b_hi i < 0)).card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ (∑ i ∈ Finset.univ.filter (fun i => b_lo i < 0), (b_lo i).natAbs) + d := by
          refine Nat.add_le_add ?_ ((Finset.card_filter_le _ _).trans_eq (Fintype.card_fin d))
          have hsub : Finset.univ.filter (fun i => b_lo i < 0) ⊆
              Finset.univ.filter (fun i => b_hi i < 0) := fun i hi =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hb_sign i).2 (Finset.mem_filter.mp hi).2⟩
          have hzero : ∀ i ∈ Finset.univ.filter (fun i => b_hi i < 0),
              i ∉ Finset.univ.filter (fun i => b_lo i < 0) → (b_lo i).natAbs = 0 := fun i hi hnot => by
            have h1 : b_hi i < 0 := (Finset.mem_filter.mp hi).2
            have h2 : ¬ (b_lo i < 0) := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            have hpos_no : ¬ (0 < b_lo i) := fun h => by have := (hb_sign i).1 h; omega
            have : b_lo i = 0 := by omega
            simp [this]
          exact le_of_eq (Finset.sum_subset hsub hzero).symm
  have hrk_gap : 2 ^ min (genPosBits b_hi Finset.univ) (genNegBits b_hi Finset.univ) ≤
      2 ^ d * (genImbalPDMatrix F b_lo Finset.univ Fml.eval).rank := by
    rw [hrk, ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  exact ⟨Fml, hbhi_nz, hb_rel, hb_sign, hwf, hbs, hpd, hlc_final, hrk, hrk_gap⟩

/-- **`Theorem 3` Part 2 (Pure-`ℚ` Standard `WordSig` Target):**
For `0 < d`, `1 ≤ Δ`, rational `1 ≤ K`, and `α : Fin d → ℚ`, rounding `w_hi i := roundUpWord K (α i)`
(`|w_hi i| = max 1 ⌈K |α i|⌉`, nonzero everywhere) yields a well-formed `SetMultilinFormula F w_hi`
of product-depth `≤ Δ` and `leafCount ≤ 3 ^ d * 2 ^ qFloor (K * treeBias Δ α)` achieving
`evalImbalancedRelRank F w_hi Finset.univ Fml.eval ≥
  (1 / 2 : ℚ) ^ (2 * d + (signedWeight w_hi Finset.univ).natAbs)`. -/
theorem lst22_theorem3_part2_wordSig (F : Type) [Field F] {d Δ : Nat} (hd : 0 < d)
    (hΔ : 1 ≤ Δ) {K : ℚ} (hK : 1 ≤ K) (α : Fin d → ℚ) :
    let w_hi : WordSig d := fun i => roundUpWord K (α i)
    ∃ Fml : SetMultilinFormula F w_hi,
      IsNonzeroWord w_hi ∧
      Fml.WellFormed ∧
      Fml.blockSet = Finset.univ ∧
      Fml.prodDepth ≤ Δ ∧
      Fml.leafCount ≤ 3 ^ d * 2 ^ qFloor (K * treeBias Δ α) ∧
      (1 / 2 : ℚ) ^ (2 * d + (signedWeight w_hi Finset.univ).natAbs) ≤
        evalImbalancedRelRank F w_hi Finset.univ Fml.eval := by
  dsimp only
  set b_lo : Fin d → ℤ := fun i => roundDownSign K (α i)
  set w_hi : WordSig d := fun i => roundUpWord K (α i)
  have hw_nz : IsNonzeroWord w_hi := fun i => by
    unfold w_hi roundUpWord
    split_ifs <;> omega
  have hfloor_ceil : ∀ x : ℚ, 0 ≤ x →
      qFloor (2 * K * x) ≤ 2 * qCeil (K * x) ∧
      2 * qCeil (K * x) ≤ qFloor (2 * K * x) + 2 := fun x hx => by
    have hK_nn : 0 ≤ K := by linarith
    have hf1 := qFloor_le (show 0 ≤ 2 * K * x by nlinarith)
    have hf2 := lt_qFloor_add_one (show 0 ≤ 2 * K * x by nlinarith)
    have hc1 := le_qCeil (show 0 ≤ K * x by nlinarith)
    have hc2 := qCeil_lt_add_one (show 0 ≤ K * x by nlinarith)
    have hq1 : ((qFloor (2 * K * x) : Nat) : ℚ) ≤ ((2 * qCeil (K * x) : Nat) : ℚ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]; linarith
    have hq2 : ((2 * qCeil (K * x) : Nat) : ℚ) < ((qFloor (2 * K * x) + 3 : Nat) : ℚ) := by
      push_cast; linarith
    have hn1 : qFloor (2 * K * x) ≤ 2 * qCeil (K * x) := by exact_mod_cast hq1
    have hn2 : 2 * qCeil (K * x) < qFloor (2 * K * x) + 3 := by exact_mod_cast hq2
    exact ⟨hn1, by omega⟩
  have hle : ∀ i : Fin d, (b_lo i).natAbs ≤ 2 * (w_hi i).natAbs := fun i => by
    unfold b_lo w_hi roundDownSign roundUpWord
    by_cases hi : 0 ≤ α i
    · rw [ite_eq_left hi, ite_eq_left hi]
      simp only [Int.natAbs_natCast]
      have hfc := (hfloor_ceil (α i) hi).1
      have hm := le_max_right 1 (qCeil (K * α i))
      omega
    · rw [ite_eq_right hi, ite_eq_right hi]
      simp only [Int.natAbs_neg, Int.natAbs_natCast]
      have hfc := (hfloor_ceil (-α i) (by linarith)).1
      have hm := le_max_right 1 (qCeil (K * (-α i)))
      omega
  have hgap2 : ∀ i : Fin d, 2 * (w_hi i).natAbs ≤ (b_lo i).natAbs + 2 := fun i => by
    unfold b_lo w_hi roundDownSign roundUpWord
    by_cases hi : 0 ≤ α i
    · rw [ite_eq_left hi, ite_eq_left hi]
      simp only [Int.natAbs_natCast]
      have hfc := (hfloor_ceil (α i) hi).2
      rcases le_total (qCeil (K * α i)) 1 with hc | hc
      · rw [max_eq_left hc]; omega
      · rw [max_eq_right hc]; omega
    · rw [ite_eq_right hi, ite_eq_right hi]
      simp only [Int.natAbs_neg, Int.natAbs_natCast]
      have hfc := (hfloor_ceil (-α i) (by linarith)).2
      rcases le_total (qCeil (K * (-α i))) 1 with hc | hc
      · rw [max_eq_left hc]; omega
      · rw [max_eq_right hc]; omega
  have hpos : ∀ i : Fin d, 0 < b_lo i → 0 < w_hi i := fun i h => by
    unfold b_lo roundDownSign at h
    unfold w_hi roundUpWord
    split_ifs at h ⊢ <;> omega
  have hneg : ∀ i : Fin d, b_lo i < 0 → w_hi i < 0 := fun i h => by
    unfold b_lo roundDownSign at h
    unfold w_hi roundUpWord
    split_ifs at h ⊢ <;> omega
  obtain ⟨Gml, _, _, _, hG_wf, hG_bs, hG_pd, hG_lc, hG_rk, _⟩ :=
    lst22_theorem3_part2_genWordVar F hd hΔ hK α
  let Fml : SetMultilinFormula F w_hi := Gml.toSetMultilin hle
  have hF_wf := Gml.toSetMultilin_wellFormed hle hG_wf
  have hF_bs := (Gml.toSetMultilin_blockSet hle).trans hG_bs
  have hF_pd := (Gml.toSetMultilin_prodDepth hle).symm ▸ hG_pd
  have hF_lc : Fml.leafCount ≤ 3 ^ d * 2 ^ qFloor (K * treeBias Δ α) := by
    rw [GenFormula.toSetMultilin_leafCount]; exact hG_lc
  have hpos_gap : 2 * posWeight w_hi Finset.univ ≤ genPosBits b_lo Finset.univ + 2 * d := by
    unfold posWeight genPosBits posIndices genPosIndices
    rw [Finset.mul_sum]
    calc ∑ i ∈ Finset.univ.filter (fun i => 0 < w_hi i), 2 * (w_hi i).natAbs
        ≤ ∑ i ∈ Finset.univ.filter (fun i => 0 < w_hi i), ((b_lo i).natAbs + 2) :=
          Finset.sum_le_sum fun i _ => hgap2 i
      _ = (∑ i ∈ Finset.univ.filter (fun i => 0 < w_hi i), (b_lo i).natAbs) +
            2 * (Finset.univ.filter (fun i => 0 < w_hi i)).card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]; ring
      _ ≤ (∑ i ∈ Finset.univ.filter (fun i => 0 < b_lo i), (b_lo i).natAbs) + 2 * d := by
          refine Nat.add_le_add ?_ (Nat.mul_le_mul_left 2
            ((Finset.card_filter_le _ _).trans_eq (Fintype.card_fin d)))
          have hsub : Finset.univ.filter (fun i => 0 < b_lo i) ⊆
              Finset.univ.filter (fun i => 0 < w_hi i) := fun i hi =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos i (Finset.mem_filter.mp hi).2⟩
          have hzero : ∀ i ∈ Finset.univ.filter (fun i => 0 < w_hi i),
              i ∉ Finset.univ.filter (fun i => 0 < b_lo i) → (b_lo i).natAbs = 0 := fun i hi hnot => by
            have h1 : 0 < w_hi i := (Finset.mem_filter.mp hi).2
            have h2 : ¬ (0 < b_lo i) := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            have h3 : ¬ (b_lo i < 0) := fun h => by have := hneg i h; omega
            have : b_lo i = 0 := by omega
            simp [this]
          exact le_of_eq (Finset.sum_subset hsub hzero).symm
  have hneg_gap : 2 * negWeight w_hi Finset.univ ≤ genNegBits b_lo Finset.univ + 2 * d := by
    unfold negWeight genNegBits negIndices genNegIndices
    rw [Finset.mul_sum]
    calc ∑ i ∈ Finset.univ.filter (fun i => w_hi i < 0), 2 * (w_hi i).natAbs
        ≤ ∑ i ∈ Finset.univ.filter (fun i => w_hi i < 0), ((b_lo i).natAbs + 2) :=
          Finset.sum_le_sum fun i _ => hgap2 i
      _ = (∑ i ∈ Finset.univ.filter (fun i => w_hi i < 0), (b_lo i).natAbs) +
            2 * (Finset.univ.filter (fun i => w_hi i < 0)).card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]; ring
      _ ≤ (∑ i ∈ Finset.univ.filter (fun i => b_lo i < 0), (b_lo i).natAbs) + 2 * d := by
          refine Nat.add_le_add ?_ (Nat.mul_le_mul_left 2
            ((Finset.card_filter_le _ _).trans_eq (Fintype.card_fin d)))
          have hsub : Finset.univ.filter (fun i => b_lo i < 0) ⊆
              Finset.univ.filter (fun i => w_hi i < 0) := fun i hi =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneg i (Finset.mem_filter.mp hi).2⟩
          have hzero : ∀ i ∈ Finset.univ.filter (fun i => w_hi i < 0),
              i ∉ Finset.univ.filter (fun i => b_lo i < 0) → (b_lo i).natAbs = 0 := fun i hi hnot => by
            have h1 : w_hi i < 0 := (Finset.mem_filter.mp hi).2
            have h2 : ¬ (b_lo i < 0) := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            have h3 : ¬ (0 < b_lo i) := fun h => by have := hpos i h; omega
            have : b_lo i = 0 := by omega
            simp [this]
          exact le_of_eq (Finset.sum_subset hsub hzero).symm
  have hrk_lb : 2 ^ (2 * min (posWeight w_hi Finset.univ) (negWeight w_hi Finset.univ)) ≤
      2 ^ (2 * d) * (imbalPDMatrix w_hi Finset.univ Fml.eval).rank := by
    have hsub := genImbalPDMatrix_rank_le_imbalPDMatrix F (S := Finset.univ) hw_nz hle hpos hneg Gml.eval
    rw [← Gml.toSetMultilin_eval hle] at hsub
    rw [hG_rk] at hsub
    have h1 := Nat.mul_le_mul_left (2 ^ (2 * d)) hsub
    rw [← pow_add] at h1
    refine (Nat.pow_le_pow_right (by norm_num) ?_).trans h1
    rcases le_total (genPosBits b_lo Finset.univ) (genNegBits b_lo Finset.univ) with hmn | hmn
    · rw [min_eq_left hmn]
      have := min_le_left (posWeight w_hi Finset.univ) (negWeight w_hi Finset.univ)
      omega
    · rw [min_eq_right hmn]
      have := min_le_right (posWeight w_hi Finset.univ) (negWeight w_hi Finset.univ)
      omega
  have htot := totalAbsWeight_eq_pos_add_neg hw_nz Finset.univ
  have hsgn := signedWeight_eq_pos_sub_neg hw_nz Finset.univ
  have hexp : 2 * min (posWeight w_hi Finset.univ) (negWeight w_hi Finset.univ) +
      (signedWeight w_hi Finset.univ).natAbs = totalAbsWeight w_hi Finset.univ := by
    rw [htot, hsgn]; omega
  have hrel_lb : (1 / 2 : ℚ) ^ (2 * d + (signedWeight w_hi Finset.univ).natAbs) ≤
      evalImbalancedRelRank F w_hi Finset.univ Fml.eval := by
    unfold evalImbalancedRelRank
    have hpos_den : (0 : ℚ) < (2 : ℚ) ^ (2 * d) * (2 : ℚ) ^ totalAbsWeight w_hi Finset.univ := by
      positivity
    have hpow_tot : (1 / 2 : ℚ) ^ (2 * d + (signedWeight w_hi Finset.univ).natAbs) *
        ((2 : ℚ) ^ (2 * d) * (2 : ℚ) ^ totalAbsWeight w_hi Finset.univ) =
        (2 : ℚ) ^ (2 * min (posWeight w_hi Finset.univ) (negWeight w_hi Finset.univ)) := by
      rw [pow_add, ← hexp, pow_add]
      have h1 : (1 / 2 : ℚ) ^ (2 * d) * (2 : ℚ) ^ (2 * d) = 1 := by rw [← mul_pow]; norm_num
      have h2 : (1 / 2 : ℚ) ^ (signedWeight w_hi Finset.univ).natAbs *
          (2 : ℚ) ^ (signedWeight w_hi Finset.univ).natAbs = 1 := by rw [← mul_pow]; norm_num
      calc ((1 / 2 : ℚ) ^ (2 * d) * (1 / 2 : ℚ) ^ (signedWeight w_hi Finset.univ).natAbs) *
            ((2 : ℚ) ^ (2 * d) * ((2 : ℚ) ^ (2 * min (posWeight w_hi Finset.univ)
              (negWeight w_hi Finset.univ)) * (2 : ℚ) ^ (signedWeight w_hi Finset.univ).natAbs))
          = ((1 / 2 : ℚ) ^ (2 * d) * (2 : ℚ) ^ (2 * d)) *
              ((1 / 2 : ℚ) ^ (signedWeight w_hi Finset.univ).natAbs *
                (2 : ℚ) ^ (signedWeight w_hi Finset.univ).natAbs) *
              (2 : ℚ) ^ (2 * min (posWeight w_hi Finset.univ) (negWeight w_hi Finset.univ)) := by
              ring
        _ = (2 : ℚ) ^ (2 * min (posWeight w_hi Finset.univ) (negWeight w_hi Finset.univ)) := by
            rw [h1, h2, one_mul, one_mul]
    rw [le_div_iff₀ (by positivity : (0 : ℚ) < (2 : ℚ) ^ totalAbsWeight w_hi Finset.univ)]
    have hrk_q : ((2 ^ (2 * min (posWeight w_hi Finset.univ) (negWeight w_hi Finset.univ)) : Nat) : ℚ) ≤
        ((2 ^ (2 * d) * (imbalPDMatrix w_hi Finset.univ Fml.eval).rank : Nat) : ℚ) := by
      exact_mod_cast hrk_lb
    push_cast at hrk_q
    calc (1 / 2 : ℚ) ^ (2 * d + (signedWeight w_hi Finset.univ).natAbs) *
          (2 : ℚ) ^ totalAbsWeight w_hi Finset.univ
        = (1 / 2 : ℚ) ^ (2 * d) *
            ((1 / 2 : ℚ) ^ (signedWeight w_hi Finset.univ).natAbs *
              (2 : ℚ) ^ totalAbsWeight w_hi Finset.univ) := by rw [pow_add]; ring
      _ = (1 / 2 : ℚ) ^ (2 * d) *
            ((1 / 2 : ℚ) ^ (2 * d + (signedWeight w_hi Finset.univ).natAbs) *
              ((2 : ℚ) ^ (2 * d) * (2 : ℚ) ^ totalAbsWeight w_hi Finset.univ)) := by
          rw [pow_add]
          have h1 : (1 / 2 : ℚ) ^ (2 * d) * (2 : ℚ) ^ (2 * d) = 1 := by rw [← mul_pow]; norm_num
          calc (1 / 2 : ℚ) ^ (2 * d) * ((1 / 2 : ℚ) ^ (signedWeight w_hi Finset.univ).natAbs *
                (2 : ℚ) ^ totalAbsWeight w_hi Finset.univ)
              = (1 / 2 : ℚ) ^ (2 * d) * ((1 / 2 : ℚ) ^ (signedWeight w_hi Finset.univ).natAbs *
                  (2 : ℚ) ^ totalAbsWeight w_hi Finset.univ) *
                  ((1 / 2 : ℚ) ^ (2 * d) * (2 : ℚ) ^ (2 * d)) := by rw [h1, mul_one]
            _ = _ := by ring
      _ = (1 / 2 : ℚ) ^ (2 * d) *
            (2 : ℚ) ^ (2 * min (posWeight w_hi Finset.univ) (negWeight w_hi Finset.univ)) := by
          rw [hpow_tot]
      _ ≤ (1 / 2 : ℚ) ^ (2 * d) *
            ((2 : ℚ) ^ (2 * d) * ((imbalPDMatrix w_hi Finset.univ Fml.eval).rank : ℚ)) :=
          mul_le_mul_of_nonneg_left hrk_q (by positivity)
      _ = ((imbalPDMatrix w_hi Finset.univ Fml.eval).rank : ℚ) := by
          have h1 : (1 / 2 : ℚ) ^ (2 * d) * (2 : ℚ) ^ (2 * d) = 1 := by rw [← mul_pow]; norm_num
          rw [← mul_assoc, h1, one_mul]
  exact ⟨Fml, hw_nz, hF_wf, hF_bs, hF_pd, hF_lc, hrel_lb⟩

/-! ## Section 3: Negation / Transpose Symmetry & Greedy Sign-Alternating Permutation -/

/-- Negated word signature `negateWord w i := -w i`. -/
def negateWord {d : Nat} (w : WordSig d) : WordSig d := fun i => -w i

/-- `negateWord w` is nonzero iff `w` is nonzero. -/
theorem negateWord_isNonzero {d : Nat} {w : WordSig d} (hw : IsNonzeroWord w) :
    IsNonzeroWord (negateWord w) := fun i => by
  simp only [negateWord]
  exact Int.neg_ne_zero.mpr (hw i)

/-- Total absolute weight is invariant under `negateWord`. -/
theorem totalAbsWeight_negateWord {d : Nat} (w : WordSig d) (S : Finset (Fin d)) :
    totalAbsWeight (negateWord w) S = totalAbsWeight w S := by
  unfold totalAbsWeight negateWord
  exact Finset.sum_congr rfl fun i _ => by simp [Int.natAbs_neg]

/-- Signed weight negates under `negateWord`. -/
theorem signedWeight_negateWord {d : Nat} (w : WordSig d) (S : Finset (Fin d)) :
    signedWeight (negateWord w) S = -signedWeight w S := by
  unfold signedWeight negateWord
  rw [Finset.sum_neg_distrib]

/-- Positive indices of `negateWord w` equal negative indices of `w`. -/
theorem posIndices_negateWord {d : Nat} (w : WordSig d) (S : Finset (Fin d)) :
    posIndices (negateWord w) S = negIndices w S := by
  ext i
  rw [posIndices, negIndices, Finset.mem_filter, Finset.mem_filter]
  exact ⟨fun ⟨hi, h⟩ => ⟨hi, by dsimp [negateWord] at h; omega⟩,
    fun ⟨hi, h⟩ => ⟨hi, by dsimp [negateWord]; omega⟩⟩

/-- Negative indices of `negateWord w` equal positive indices of `w`. -/
theorem negIndices_negateWord {d : Nat} (w : WordSig d) (S : Finset (Fin d)) :
    negIndices (negateWord w) S = posIndices w S := by
  ext i
  rw [posIndices, negIndices, Finset.mem_filter, Finset.mem_filter]
  exact ⟨fun ⟨hi, h⟩ => ⟨hi, by dsimp [negateWord] at h; omega⟩,
    fun ⟨hi, h⟩ => ⟨hi, by dsimp [negateWord]; omega⟩⟩

/-- Variable bijection `WordVar w ≃ WordVar (negateWord w)` preserving block index. -/
def negWordVarEquiv {d : Nat} (w : WordSig d) : WordVar w ≃ WordVar (negateWord w) where
  toFun v := ⟨v.1, Fin.cast (by simp [negateWord, Int.natAbs_neg]) v.2⟩
  invFun v := ⟨v.1, Fin.cast (by simp [negateWord, Int.natAbs_neg]) v.2⟩
  left_inv v := by rcases v with ⟨i, a⟩; rfl
  right_inv v := by rcases v with ⟨i, a⟩; rfl

/-- Equivalence `PosMono (negateWord w) S ≃ NegMono w S`. -/
private def posMonoNegateEquiv {d : Nat} (w : WordSig d) (S : Finset (Fin d)) :
    PosMono (negateWord w) S ≃ NegMono w S where
  toFun p i := Fin.cast (by simp [negateWord, Int.natAbs_neg])
    (p ⟨i.1, (posIndices_negateWord w S).symm ▸ i.2⟩)
  invFun q i := Fin.cast (by simp [negateWord, Int.natAbs_neg])
    (q ⟨i.1, (posIndices_negateWord w S) ▸ i.2⟩)
  left_inv p := by ext i; simp
  right_inv q := by ext i; simp

/-- Equivalence `NegMono (negateWord w) S ≃ PosMono w S`. -/
private def negMonoNegateEquiv {d : Nat} (w : WordSig d) (S : Finset (Fin d)) :
    NegMono (negateWord w) S ≃ PosMono w S where
  toFun q i := Fin.cast (by simp [negateWord, Int.natAbs_neg])
    (q ⟨i.1, (negIndices_negateWord w S).symm ▸ i.2⟩)
  invFun p i := Fin.cast (by simp [negateWord, Int.natAbs_neg])
    (p ⟨i.1, (negIndices_negateWord w S) ▸ i.2⟩)
  left_inv q := by ext i; simp
  right_inv p := by ext i; simp

private theorem mapDomain_equiv_apply {α β M : Type*} [AddCommMonoid M]
    (e : α ≃ β) (f : α →₀ M) (b : β) :
    Finsupp.mapDomain e f b = f (e.symm b) := by
  classical
  rw [Finsupp.mapDomain_apply e f b, Finsupp.sum]
  by_cases hm : e.symm b ∈ f.support
  · rw [Finset.sum_eq_single (e.symm b)]
    · simp
    · intro a _ ha
      rw [Finsupp.single_apply, ite_eq_right]
      intro h
      exact absurd ((e.symm_apply_eq.mpr h.symm).symm) ha
    · intro hnot; exact absurd hm hnot
  · rw [Finsupp.notMem_support_iff.mp hm]
    refine Finset.sum_eq_zero fun a ha => ?_
    rw [Finsupp.single_apply, ite_eq_right]
    intro h
    exact hm (((e.symm_apply_eq.mpr h.symm).symm) ▸ ha)

private theorem coeff_rename_equiv {R : Type} [CommSemiring R] {α β : Type*}
    (e : α ≃ β) (P : MvPolynomial α R) (μ : β →₀ Nat) :
    (MvPolynomial.rename e P).coeff μ = P.coeff (Finsupp.mapDomain e.symm μ) := by
  have heq : μ = Finsupp.mapDomain e (Finsupp.mapDomain e.symm μ) := by
    ext b
    rw [mapDomain_equiv_apply, mapDomain_equiv_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
  nth_rw 1 [heq]
  exact MvPolynomial.coeff_rename_mapDomain (⇑e) e.injective P _

private theorem combineWordMono_rename_negateWord {d : Nat} (w : WordSig d) (S : Finset (Fin d))
    (p : PosMono (negateWord w) S) (q : NegMono (negateWord w) S) :
    Finsupp.mapDomain (negWordVarEquiv w)
        (combineWordMono w S (negMonoNegateEquiv w S q) (posMonoNegateEquiv w S p)) =
      combineWordMono (negateWord w) S p q := by
  ext ⟨i, a⟩
  rw [mapDomain_equiv_apply]
  simp only [combineWordMono, Finsupp.add_apply, posMonoExp_apply, negMonoExp_apply,
    negWordVarEquiv, Equiv.coe_fn_symm_mk]
  have hpi : i ∈ posIndices (negateWord w) S ↔ i ∈ negIndices w S := by
    rw [posIndices_negateWord]
  have hni : i ∈ negIndices (negateWord w) S ↔ i ∈ posIndices w S := by
    rw [negIndices_negateWord]
  by_cases hp : i ∈ posIndices (negateWord w) S
  · have hn : i ∉ negIndices (negateWord w) S :=
      Finset.disjoint_left.mp (disjoint_posIndices_negIndices _ _) hp
    have hnw : i ∈ negIndices w S := hpi.mp hp
    have hpw : i ∉ posIndices w S := hni.not.mp hn
    simp only [hp, hn, hnw, hpw, ↓reduceDIte, zero_add, add_zero, posMonoNegateEquiv,
      Equiv.coe_fn_mk, Fin.ext_iff, Fin.val_cast]
  · by_cases hn : i ∈ negIndices (negateWord w) S
    · have hpw : i ∈ posIndices w S := hni.mp hn
      have hnw : i ∉ negIndices w S := hpi.not.mp hp
      simp only [hp, hn, hpw, hnw, ↓reduceDIte, add_zero, zero_add, negMonoNegateEquiv,
        Equiv.coe_fn_mk, Fin.ext_iff, Fin.val_cast]
    · have hpw : i ∉ posIndices w S := hni.not.mp hn
      have hnw : i ∉ negIndices w S := hpi.not.mp hp
      simp [hp, hn, hpw, hnw]

/-- Matrix rank invariance under `Equiv` row/column reindexing. -/
private theorem matrix_rank_submatrix_equiv {α α' β β' F : Type*} [Fintype α] [Fintype α']
    [Fintype β] [Fintype β'] [Field F] (A : Matrix α β F) (e₁ : α' ≃ α) (e₂ : β' ≃ β) :
    (A.submatrix e₁ e₂).rank = A.rank := by
  refine le_antisymm (Matrix.rank_submatrix_le A e₁ e₂) ?_
  have hrec : (A.submatrix e₁ e₂).submatrix e₁.symm e₂.symm = A := by
    ext i j; simp [Matrix.submatrix_apply]
  nth_rw 1 [← hrec]
  exact Matrix.rank_submatrix_le (A.submatrix e₁ e₂) e₁.symm e₂.symm

/-- Any block-preserving equivalence of word variables preserves `IsSetMultilinearOn`. -/
private theorem isSetMultilinearOn_rename_equiv {R : Type} [CommSemiring R] {d : Nat}
    {w₁ w₂ : WordSig d} {S : Finset (Fin d)} (e : WordVar w₁ ≃ WordVar w₂)
    (he : ∀ v, (e v).1 = v.1) {P : MvPolynomial (WordVar w₁) R}
    (hsm : IsSetMultilinearOn w₁ S P) :
    IsSetMultilinearOn w₂ S (MvPolynomial.rename e P) := by
  classical
  have he_symm : ∀ v, (e.symm v).1 = v.1 := fun v => by
    have h := (he (e.symm v)).symm
    simpa using h
  intro μ hμ
  rw [MvPolynomial.mem_support_iff, coeff_rename_equiv] at hμ
  have hm := hsm (Finsupp.mapDomain e.symm μ) (MvPolynomial.mem_support_iff.mpr hμ)
  refine ⟨fun i hi => ?_, fun i hi a => ?_⟩
  · let toA : Fin (4 ^ (w₁ i).natAbs) → Fin (4 ^ (w₂ i).natAbs) := fun a =>
      Fin.cast (by rw [he ⟨i, a⟩]) (e ⟨i, a⟩).2
    let invA : Fin (4 ^ (w₂ i).natAbs) → Fin (4 ^ (w₁ i).natAbs) := fun b =>
      Fin.cast (by rw [he_symm ⟨i, b⟩]) (e.symm ⟨i, b⟩).2
    have hmk_to : ∀ a, (⟨i, toA a⟩ : WordVar w₂) = e ⟨i, a⟩ := fun a =>
      Sigma.ext (he ⟨i, a⟩).symm ((Fin.heq_ext_iff (by rw [he ⟨i, a⟩])).mpr (by simp [toA]))
    have hmk_inv : ∀ b, (⟨i, invA b⟩ : WordVar w₁) = e.symm ⟨i, b⟩ := fun b =>
      Sigma.ext (he_symm ⟨i, b⟩).symm ((Fin.heq_ext_iff (by rw [he_symm ⟨i, b⟩])).mpr (by simp [invA]))
    let φ : Fin (4 ^ (w₁ i).natAbs) ≃ Fin (4 ^ (w₂ i).natAbs) :=
      ⟨toA, invA,
        fun a => Fin.ext (by
          have h := congrArg (fun v : WordVar w₁ => v.2.val)
            ((hmk_inv (toA a)).trans ((congrArg e.symm (hmk_to a)).trans (e.symm_apply_apply _)))
          simpa [invA] using h),
        fun b => Fin.ext (by
          have h := congrArg (fun v : WordVar w₂ => v.2.val)
            ((hmk_to (invA b)).trans ((congrArg e (hmk_inv b)).trans (e.apply_symm_apply _)))
          simpa [toA] using h)⟩
    have hbij : (∑ a : Fin (4 ^ (w₁ i).natAbs), (Finsupp.mapDomain e.symm μ) ⟨i, a⟩) =
        ∑ b : Fin (4 ^ (w₂ i).natAbs), μ ⟨i, b⟩ :=
      Fintype.sum_equiv φ _ _ fun a => by
        have hφ : φ a = toA a := rfl
        rw [mapDomain_equiv_apply, Equiv.symm_symm, hφ, hmk_to a]
    rw [← hbij, hm.1 i hi]
  · let b : Fin (4 ^ (w₁ i).natAbs) := Fin.cast (by rw [he_symm ⟨i, a⟩]) (e.symm ⟨i, a⟩).2
    have hmk : (⟨i, b⟩ : WordVar w₁) = e.symm ⟨i, a⟩ :=
      Sigma.ext (he_symm ⟨i, a⟩).symm ((Fin.heq_ext_iff (by rw [he_symm ⟨i, a⟩])).mpr (by simp [b]))
    have hzero := hm.2 i hi b
    rw [hmk, mapDomain_equiv_apply, Equiv.symm_symm, e.apply_symm_apply] at hzero
    exact hzero

/-- Exact equality `evalImbalancedRelRank (negateWord w) (rename e P) = evalImbalancedRelRank w P`
via `Matrix.rank_transpose`. -/
theorem evalImbalancedRelRank_rename_negateWord (F : Type) [Field F] {d : Nat}
    (w : WordSig d) (S : Finset (Fin d)) (P : MvPolynomial (WordVar w) F) :
    evalImbalancedRelRank F (negateWord w) S (MvPolynomial.rename (negWordVarEquiv w) P) =
      evalImbalancedRelRank F w S P := by
  classical
  unfold evalImbalancedRelRank
  rw [totalAbsWeight_negateWord]
  congr 1
  have hmat : imbalPDMatrix (negateWord w) S (MvPolynomial.rename (negWordVarEquiv w) P) =
      (imbalPDMatrix w S P)ᵀ.submatrix (posMonoNegateEquiv w S) (negMonoNegateEquiv w S) := by
    ext p q
    simp only [imbalPDMatrix, Matrix.of_apply, Matrix.submatrix_apply, Matrix.transpose_apply]
    rw [← combineWordMono_rename_negateWord w S p q]
    exact MvPolynomial.coeff_rename_mapDomain (⇑(negWordVarEquiv w)) (negWordVarEquiv w).injective P _
  rw [hmat, matrix_rank_submatrix_equiv, Matrix.rank_transpose]

/-- Maximum word-entry magnitude `greedyMaxEntry w := sup_i |w i|`. -/
def greedyMaxEntry {d : Nat} (w : WordSig d) : Nat :=
  Finset.univ.sup fun i => (w i).natAbs

/-- Greedy prefix-sum cap `greedyBound w := max (sup_i |w i|) |∑ i, w i|`.
Notice whenever `0 < d`, `IsNonzeroWord w`, and `|∑ i, w i| ≤ 1`, `greedyBound w = greedyMaxEntry w`. -/
def greedyBound {d : Nat} (w : WordSig d) : Nat :=
  max (greedyMaxEntry w) (signedWeight w Finset.univ).natAbs

/-- When `0 < d`, `IsNonzeroWord w`, and `|∑ w| ≤ 1`, `greedyBound w = greedyMaxEntry w`. -/
theorem greedyBound_eq_maxEntry_of_balanced {d : Nat} (hd : 0 < d) {w : WordSig d}
    (hw : IsNonzeroWord w) (hbal : (signedWeight w Finset.univ).natAbs ≤ 1) :
    greedyBound w = greedyMaxEntry w := by
  have hm : 1 ≤ greedyMaxEntry w := by
    have h0 := hw ⟨0, hd⟩
    have hle : (w ⟨0, hd⟩).natAbs ≤ greedyMaxEntry w :=
      Finset.le_sup (f := fun i => (w i).natAbs) (Finset.mem_univ (⟨0, hd⟩ : Fin d))
    omega
  unfold greedyBound
  exact max_eq_left (hbal.trans hm)

-- Greedy single-step selection from remaining indices `rem`: pick a positive index if
-- `cur ≤ 0` (when available), or a negative index if `0 < cur` (when available).
private noncomputable def greedyStepNext {d : Nat} (w : WordSig d) (cur : ℤ)
    (rem : Finset (Fin d)) (hrem : rem.Nonempty) : Fin d :=
  if cur ≤ 0 then
    if hpos : (rem.filter fun i => 0 < w i).Nonempty then hpos.choose
    else hrem.choose
  else
    if hneg : (rem.filter fun i => w i < 0).Nonempty then hneg.choose
    else hrem.choose

private theorem greedyStepNext_mem {d : Nat} (w : WordSig d) (cur : ℤ)
    (rem : Finset (Fin d)) (hrem : rem.Nonempty) :
    greedyStepNext w cur rem hrem ∈ rem := by
  unfold greedyStepNext
  split_ifs with hcur hpos hneg
  · exact (Finset.mem_filter.mp hpos.choose_spec).1
  · exact hrem.choose_spec
  · exact (Finset.mem_filter.mp hneg.choose_spec).1
  · exact hrem.choose_spec

-- Trajectory state `(curSum, remainingSet, reversedPrefixList)` of the greedy sign-alternating
-- ordering at step `t : Nat`.
private noncomputable def greedyState {d : Nat} (w : WordSig d) :
    Nat → ℤ × Finset (Fin d) × List (Fin d)
  | 0 => (0, Finset.univ, [])
  | t + 1 =>
      let s := greedyState w t
      if hne : s.2.1.Nonempty then
        let x := greedyStepNext w s.1 s.2.1 hne
        (s.1 + w x, s.2.1.erase x, x :: s.2.2)
      else s

private theorem greedyState_card_add {d : Nat} (w : WordSig d) :
    ∀ t ≤ d, (greedyState w t).2.1.card + t = d ∧ (greedyState w t).2.2.length = t := by
  intro t ht
  induction t with
  | zero => simp [greedyState]
  | succ t ih =>
      obtain ⟨hcard, hlen⟩ := ih (Nat.le_of_succ_le ht)
      have hne : (greedyState w t).2.1.Nonempty := Finset.card_pos.mp (by omega)
      simp only [greedyState, hne, ↓reduceDIte]
      have hmem := greedyStepNext_mem w (greedyState w t).1 (greedyState w t).2.1 hne
      rw [Finset.card_erase_of_mem hmem, List.length_cons]
      omega

private theorem greedyState_nodup_disj {d : Nat} (w : WordSig d) :
    ∀ t : Nat,
      (greedyState w t).2.2.Nodup ∧
      (∀ i ∈ (greedyState w t).2.2, i ∉ (greedyState w t).2.1) ∧
      (∀ i : Fin d, i ∈ (greedyState w t).2.2 ∨ i ∈ (greedyState w t).2.1) := by
  intro t
  induction t with
  | zero => simp [greedyState]
  | succ t ih =>
      rcases ih with ⟨hnd, hdisj, hcov⟩
      by_cases hne : (greedyState w t).2.1.Nonempty
      · simp only [greedyState, hne, ↓reduceDIte]
        set x := greedyStepNext w (greedyState w t).1 (greedyState w t).2.1 hne
        have hx_rem : x ∈ (greedyState w t).2.1 :=
          greedyStepNext_mem w (greedyState w t).1 (greedyState w t).2.1 hne
        have hx_not_l : x ∉ (greedyState w t).2.2 := fun hx => hdisj x hx hx_rem
        refine ⟨List.nodup_cons.mpr ⟨hx_not_l, hnd⟩, fun i hi => ?_, fun i => ?_⟩
        · rcases List.mem_cons.mp hi with rfl | hi'
          · exact Finset.notMem_erase x _
          · exact fun hmem => hdisj i hi' (Finset.erase_subset _ _ hmem)
        · by_cases hix : i = x
          · subst hix; exact Or.inl List.mem_cons_self
          · rcases hcov i with hil | hir
            · exact Or.inl (List.mem_cons_of_mem x hil)
            · exact Or.inr (Finset.mem_erase.mpr ⟨hix, hir⟩)
      · simp only [greedyState, hne, ↓reduceDIte]
        exact ⟨hnd, hdisj, hcov⟩

private theorem greedyState_sum {d : Nat} (w : WordSig d) :
    ∀ t : Nat,
      (greedyState w t).1 = ((greedyState w t).2.2.map w).sum ∧
      (greedyState w t).1 + ∑ j ∈ (greedyState w t).2.1, w j = signedWeight w Finset.univ := by
  intro t
  induction t with
  | zero => simp [greedyState, signedWeight]
  | succ t ih =>
      by_cases hne : (greedyState w t).2.1.Nonempty
      · simp only [greedyState, hne, ↓reduceDIte]
        set x := greedyStepNext w (greedyState w t).1 (greedyState w t).2.1 hne
        have hx_rem : x ∈ (greedyState w t).2.1 :=
          greedyStepNext_mem w (greedyState w t).1 (greedyState w t).2.1 hne
        refine ⟨?_, ?_⟩
        · simp only [List.map_cons, List.sum_cons, ih.1]; ring
        · have hadd := Finset.add_sum_erase (greedyState w t).2.1 w hx_rem
          linarith [ih.2]
      · simp only [greedyState, hne, ↓reduceDIte]
        exact ih

private theorem greedyState_bounds {d : Nat} {w : WordSig d} (hw : IsNonzeroWord w) :
    ∀ t : Nat,
      (-((greedyMaxEntry w : Nat) : ℤ) ≤ (greedyState w t).1 ∨
        ∀ j ∈ (greedyState w t).2.1, w j < 0) ∧
      ((greedyState w t).1 ≤ ((greedyMaxEntry w : Nat) : ℤ) ∨
        ∀ j ∈ (greedyState w t).2.1, 0 < w j) := by
  intro t
  induction t with
  | zero =>
      refine ⟨Or.inl ?_, Or.inl ?_⟩
      · simp [greedyState]
      · simp [greedyState]
  | succ t ih =>
      by_cases hne : (greedyState w t).2.1.Nonempty
      · simp only [greedyState, hne, ↓reduceDIte]
        set cur := (greedyState w t).1
        set rem := (greedyState w t).2.1
        set x := greedyStepNext w cur rem hne
        have hx_rem : x ∈ rem := greedyStepNext_mem w cur rem hne
        have hx_bd : (w x).natAbs ≤ greedyMaxEntry w :=
          Finset.le_sup (f := fun i => (w i).natAbs) (Finset.mem_univ x)
        rcases ih with ⟨hlo, hhi⟩
        by_cases hcur : cur ≤ 0
        · by_cases hpos : (rem.filter fun i => 0 < w i).Nonempty
          · have hx_pos : x = hpos.choose := by
              dsimp only [x, greedyStepNext]
              rw [ite_eq_left hcur, dite_eq_left hpos]
            have hwx : 0 < w x := by
              rw [hx_pos]; exact (Finset.mem_filter.mp hpos.choose_spec).2
            refine ⟨Or.inl ?_, Or.inl ?_⟩
            · rcases hlo with h1 | hall
              · omega
              · exact absurd hwx (not_lt.mpr (le_of_lt (hall x hx_rem)))
            · omega
          · have hall_neg : ∀ j ∈ rem, w j < 0 := fun j hj => by
              by_contra hn
              exact hpos ⟨j, Finset.mem_filter.mpr ⟨hj, by have := hw j; omega⟩⟩
            refine ⟨Or.inr fun j hj => hall_neg j (Finset.erase_subset _ _ hj), Or.inl ?_⟩
            have hwx : w x < 0 := hall_neg x hx_rem
            rcases hhi with h1 | hall
            · omega
            · exact absurd hwx (not_lt.mpr (le_of_lt (hall x hx_rem)))
        · have hcur_pos : 0 < cur := by omega
          by_cases hneg : (rem.filter fun i => w i < 0).Nonempty
          · have hx_neg : x = hneg.choose := by
              dsimp only [x, greedyStepNext]
              rw [ite_eq_right hcur, dite_eq_left hneg]
            have hwx : w x < 0 := by
              rw [hx_neg]; exact (Finset.mem_filter.mp hneg.choose_spec).2
            refine ⟨Or.inl ?_, Or.inl ?_⟩
            · omega
            · rcases hhi with h1 | hall
              · omega
              · exact absurd hwx (not_lt.mpr (le_of_lt (hall x hx_rem)))
          · have hall_pos : ∀ j ∈ rem, 0 < w j := fun j hj => by
              by_contra hn
              exact hneg ⟨j, Finset.mem_filter.mpr ⟨hj, by have := hw j; omega⟩⟩
            refine ⟨Or.inl ?_, Or.inr fun j hj => hall_pos j (Finset.erase_subset _ _ hj)⟩
            have hwx : 0 < w x := hall_pos x hx_rem
            rcases hlo with h1 | hall
            · omega
            · exact absurd hwx (not_lt.mpr (le_of_lt (hall x hx_rem)))
      · simp only [greedyState, hne, ↓reduceDIte]
        exact ih

private theorem greedyState_natAbs_le {d : Nat} {w : WordSig d} (hw : IsNonzeroWord w) (t : Nat) :
    ((greedyState w t).1).natAbs ≤ greedyBound w := by
  have hsum := (greedyState_sum w t).2
  rcases greedyState_bounds hw t with ⟨hlo, hhi⟩
  unfold greedyBound
  by_cases h_ge : -((greedyMaxEntry w : Nat) : ℤ) ≤ (greedyState w t).1
  · by_cases h_le : (greedyState w t).1 ≤ ((greedyMaxEntry w : Nat) : ℤ)
    · exact le_trans (by omega) (le_max_left _ _)
    · rcases hhi with hbad | hall
      · exact absurd hbad h_le
      · have hrem_nn : 0 ≤ ∑ j ∈ (greedyState w t).2.1, w j :=
          Finset.sum_nonneg fun j hj => le_of_lt (hall j hj)
        exact le_trans (by omega) (le_max_right _ _)
  · rcases hlo with hbad | hall
    · exact absurd hbad h_ge
    · have hrem_np : ∑ j ∈ (greedyState w t).2.1, w j ≤ 0 :=
        Finset.sum_nonpos fun j hj => le_of_lt (hall j hj)
      exact le_trans (by omega) (le_max_right _ _)

private theorem greedyState_take_reverse {d : Nat} (w : WordSig d) :
    ∀ u t : Nat, t ≤ u → u ≤ d →
      ((greedyState w u).2.2.reverse.take t) = (greedyState w t).2.2.reverse := by
  intro u
  induction u with
  | zero =>
      intro t htu _
      have ht0 : t = 0 := by omega
      subst ht0; rfl
  | succ u ih =>
      intro t htu hud
      rcases eq_or_lt_of_le htu with rfl | hlt
      · exact List.take_of_length_le (by
          have hlen := (greedyState_card_add w (u + 1) hud).2
          rw [List.length_reverse]; omega)
      · have hle : t ≤ u := Nat.le_of_lt_succ hlt
        have hne : (greedyState w u).2.1.Nonempty :=
          Finset.card_pos.mp (by have := (greedyState_card_add w u (by omega)).1; omega)
        simp only [greedyState, hne, ↓reduceDIte, List.reverse_cons]
        have hlen : (greedyState w u).2.2.reverse.length = u := by
          rw [List.length_reverse]
          exact (greedyState_card_add w u (by omega)).2
        rw [List.take_append_of_le_length (by omega)]
        exact ih t hle (by omega)

/-- Canonical greedy sign-alternating permutation `greedyAltPerm w : Equiv.Perm (Fin d)`
whose prefix sums never exceed `greedyBound w = max (sup_i |w i|) |∑ w|`. -/
noncomputable def greedyAltPerm {d : Nat} (w : WordSig d) : Equiv.Perm (Fin d) :=
  let L := (greedyState w d).2.2.reverse
  have hlen : L.length = d := by
    dsimp only [L]
    rw [List.length_reverse]
    exact (greedyState_card_add w d le_rfl).2
  have hnd : L.Nodup := by
    dsimp only [L]
    exact List.nodup_reverse.mpr (greedyState_nodup_disj w d).1
  let f : Fin d → Fin d := fun t => L[t.val]'(hlen.symm ▸ t.isLt)
  have hinj : Function.Injective f := fun t₁ t₂ heq => by
    have hval := (List.nodup_iff_injective_getElem.mp hnd)
      (a₁ := ⟨t₁.val, hlen.symm ▸ t₁.isLt⟩) (a₂ := ⟨t₂.val, hlen.symm ▸ t₂.isLt⟩) heq
    exact Fin.ext (congrArg (fun u : Fin L.length => u.val) hval)
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)

/-- Prefix signed weight of permuted sequence `t ↦ w (σ t)` over the first `t` steps (`k < t`). -/
def greedyPrefix {d : Nat} (w : WordSig d) (σ : Equiv.Perm (Fin d)) (t : Nat) : ℤ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin d => k.val < t), w (σ k)

/-- Prefix sum at step `0` is `0`. -/
@[simp] theorem greedyPrefix_zero {d : Nat} (w : WordSig d) (σ : Equiv.Perm (Fin d)) :
    greedyPrefix w σ 0 = 0 := by simp [greedyPrefix]

/-- One-step recurrence `greedyPrefix w σ (t + 1) = greedyPrefix w σ t + w (σ t)`. -/
theorem greedyPrefix_succ {d : Nat} (w : WordSig d) (σ : Equiv.Perm (Fin d)) (t : Fin d) :
    greedyPrefix w σ (t.val + 1) = greedyPrefix w σ t.val + w (σ t) := by
  classical
  unfold greedyPrefix
  have hins : Finset.univ.filter (fun k : Fin d => k.val < t.val + 1) =
      insert t (Finset.univ.filter (fun k : Fin d => k.val < t.val)) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hins, Finset.sum_insert (by simp), add_comm]

/-- Full-length prefix sum equals `signedWeight w Finset.univ`. -/
theorem greedyPrefix_all {d : Nat} (w : WordSig d) (σ : Equiv.Perm (Fin d)) :
    greedyPrefix w σ d = signedWeight w Finset.univ := by
  unfold greedyPrefix signedWeight
  have hfilt : Finset.univ.filter (fun k : Fin d => k.val < d) = Finset.univ := by ext k; simp
  rw [hfilt]; exact Equiv.sum_comp σ w

/-- `greedyPrefix w (greedyAltPerm w) t` agrees with `(greedyState w t).1` for all `t ≤ d`. -/
theorem greedyPrefix_greedyAltPerm_eq_state {d : Nat} (w : WordSig d) :
    ∀ t ≤ d, greedyPrefix w (greedyAltPerm w) t = (greedyState w t).1 := by
  intro t ht
  set L := (greedyState w d).2.2.reverse
  have hlen : L.length = d := by
    dsimp only [L]; rw [List.length_reverse]; exact (greedyState_card_add w d le_rfl).2
  have hsum_state : (greedyState w t).1 = ((L.take t).map w).sum := by
    rw [greedyState_take_reverse w d t ht le_rfl, List.map_reverse, List.sum_reverse]
    exact (greedyState_sum w t).1
  rw [hsum_state]
  unfold greedyPrefix
  have hLt : ∀ m < t, m < L.length := fun m hm => by rw [hlen]; exact hm.trans_le ht
  have hL_take : L.take t = List.ofFn (fun k : Fin t => L[k.val]'(hLt k.val k.isLt)) := by
    apply List.ext_getElem
    · rw [List.length_take, hlen, min_eq_left ht, List.length_ofFn]
    · intro i hi1 hi2; simp [List.getElem_take, List.getElem_ofFn]
  have hsum_take : ((L.take t).map w).sum = ∑ k : Fin t, w (L[k.val]'(hLt k.val k.isLt)) := by
    rw [hL_take, List.map_ofFn, List.sum_ofFn]; rfl
  rw [hsum_take]; symm
  refine Finset.sum_bij (fun (k : Fin t) _ => (⟨k.val, Nat.lt_of_lt_of_le k.isLt ht⟩ : Fin d))
    (fun k _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩)
    (fun _ _ _ _ h => Fin.ext (congrArg (fun u : Fin d => u.val) h))
    (fun b hb => ⟨⟨b.val, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun k _ => by
      have happly : greedyAltPerm w ⟨k.val, Nat.lt_of_lt_of_le k.isLt ht⟩ =
          L[k.val]'(hLt k.val k.isLt) := rfl
      rw [happly])

/-- Prefix-sum bound `|greedyPrefix w (greedyAltPerm w) t| ≤ greedyBound w` for all `t ≤ d`. -/
theorem greedyPrefix_natAbs_le {d : Nat} {w : WordSig d} (hw : IsNonzeroWord w)
    (t : Nat) (ht : t ≤ d) :
    (greedyPrefix w (greedyAltPerm w) t).natAbs ≤ greedyBound w := by
  rw [greedyPrefix_greedyAltPerm_eq_state w t ht]; exact greedyState_natAbs_le hw t

/-! ## Section 4: Greedy-Permuted `IMM` Projection, Two-Pass Uniqueness, & `Lemma 7` -/

private theorem mem_pos_or_neg {d : Nat} {w : WordSig d} (hw : IsNonzeroWord w) (i : Fin d) :
    i ∈ posIndices w Finset.univ ∨ i ∈ negIndices w Finset.univ := by
  have hne := hw i
  by_cases h : 0 < w i
  · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)

private def immStepCond {d : Nat} (w : WordSig d) (t : Fin d) (i j : Nat) : Prop :=
  let σ := greedyAltPerm w; let pt := greedyPrefix w σ t.val
  let pt1 := greedyPrefix w σ (t.val + 1); let wt := w (σ t); let wa := wt.natAbs
  if 0 ≤ pt then
    if 0 < wt then i < 4 ^ pt.natAbs ∧ j / 4 ^ wa = i
    else if 0 ≤ pt1 then j < 4 ^ pt1.natAbs ∧ i / 4 ^ wa = j
    else i < 4 ^ pt.natAbs ∧ j < 4 ^ pt1.natAbs
  else
    if wt < 0 then i < 4 ^ pt.natAbs ∧ j / 4 ^ wa = i
    else if pt1 < 0 then j < 4 ^ pt1.natAbs ∧ i / 4 ^ wa = j
    else i < 4 ^ pt.natAbs ∧ j < 4 ^ pt1.natAbs

private noncomputable def immStepVal {d : Nat} (w : WordSig d) (t : Fin d) (i j : Nat) : Nat :=
  let σ := greedyAltPerm w; let pt := greedyPrefix w σ t.val
  let pt1 := greedyPrefix w σ (t.val + 1); let wt := w (σ t); let wa := wt.natAbs
  if 0 ≤ pt then
    if 0 < wt then j % 4 ^ wa else if 0 ≤ pt1 then i % 4 ^ wa else i * 4 ^ pt1.natAbs + j
  else
    if wt < 0 then j % 4 ^ wa else if pt1 < 0 then i % 4 ^ wa else i * 4 ^ pt1.natAbs + j

private noncomputable def immStepIdx {d : Nat} (w : WordSig d) (t : Fin d) (i j : Nat) :
    Fin (4 ^ (w (greedyAltPerm w t)).natAbs) :=
  ⟨immStepVal w t i j % 4 ^ (w (greedyAltPerm w t)).natAbs, Nat.mod_lt _ (by positivity)⟩

-- Six-case permuted `IMM_{4 ^ greedyBound w, d} → Option (WordVar w)` projection when
-- `0 ≤ signedWeight w Finset.univ`.
private noncomputable def immStepOptPos {d : Nat} (w : WordSig d) (_hw : IsNonzeroWord w)
    (t : Fin d) (i j : Fin (4 ^ greedyBound w)) : Option (WordVar w) :=
  open Classical in
  if immStepCond w t i.val j.val then some ⟨greedyAltPerm w t, immStepIdx w t i.val j.val⟩
  else none

-- Lifted flat `IMM_{4 ^ greedyBound w, d}` input-variable projection for `0 ≤ signedWeight`.
private noncomputable def immWordOptPos {d : Nat} (w : WordSig d) (hw : IsNonzeroWord w) :
    Fin (d * (4 ^ greedyBound w * 4 ^ greedyBound w)) → Option (WordVar w) := fun v =>
  let a := finProdFinEquiv.symm v
  let b := finProdFinEquiv.symm a.2
  immStepOptPos w hw a.1 b.1 b.2

private theorem immWordOptPos_immVar {d : Nat} (w : WordSig d) (hw : IsNonzeroWord w)
    (t : Fin d) (i j : Fin (4 ^ greedyBound w)) :
    immWordOptPos w hw (immVar t i j) = immStepOptPos w hw t i j := by
  simp [immWordOptPos, immVar]

/-- Unified greedy-permuted `IMM_{4 ^ greedyBound w, d} → Option (WordVar w)` variable projection
for every nonzero word `w : WordSig d` (handling negative `signedWeight w Finset.univ` via
`negateWord` + `negWordVarEquiv`). -/
noncomputable def immWordOpt {d : Nat} (w : WordSig d) (hw : IsNonzeroWord w) :
    Fin (d * (4 ^ greedyBound w * 4 ^ greedyBound w)) → Option (WordVar w) :=
  if 0 ≤ signedWeight w Finset.univ then
    immWordOptPos w hw
  else
    fun v =>
      ((immWordOptPos (negateWord w) (negateWord_isNonzero hw)
        (Fin.cast (by simp [greedyBound, greedyMaxEntry, negateWord, signedWeight_negateWord,
          Int.natAbs_neg]) v)).map (negWordVarEquiv w).symm)

/-- **Greedy-Permuted `IMM` Polynomial (`immWordPolyPerm`):**
image of `immPoly F (4 ^ greedyBound w) d` under the variable-or-zero map `immWordOpt w hw`. -/
noncomputable def immWordPolyPerm (F : Type) [CommSemiring F] {d : Nat}
    (w : WordSig d) (hw : IsNonzeroWord w) :
    MvPolynomial (WordVar w) F :=
  MvPolynomial.aeval (optVarEval (immWordOpt w hw)) (immPoly F (4 ^ greedyBound w) d)

private noncomputable def immWordPolyPermPos (F : Type) [CommSemiring F] {d : Nat}
    (w : WordSig d) (hw : IsNonzeroWord w) : MvPolynomial (WordVar w) F :=
  MvPolynomial.aeval (optVarEval (immWordOptPos w hw)) (immPoly F (4 ^ greedyBound w) d)

private noncomputable def bwdPosState {d : Nat} (w : WordSig d) (hw : IsNonzeroWord w)
    (q : NegMono w Finset.univ) : Nat → Nat
  | t =>
      if h : d ≤ t then 0
      else
        let σ := greedyAltPerm w
        let ti : Fin d := ⟨t, Nat.lt_of_not_ge h⟩
        let pt1 := greedyPrefix w σ (t + 1)
        let wt := w (σ ti)
        let next := bwdPosState w hw q (t + 1)
        if 0 < wt then next / 4 ^ wt.natAbs
        else
          let qval := if hwt : w (σ ti) < 0 then
            (q ⟨σ ti, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwt⟩⟩).val else 0
          if 0 ≤ pt1 then next * 4 ^ wt.natAbs + qval else qval / 4 ^ pt1.natAbs
  termination_by t => d - t

private theorem bwdPosState_pos {d : Nat} (w : WordSig d) (hw : IsNonzeroWord w)
    (q : NegMono w Finset.univ) {t : Nat} (ht : t < d)
    (hwt : 0 < w (greedyAltPerm w ⟨t, ht⟩)) :
    bwdPosState w hw q t = bwdPosState w hw q (t + 1) / 4 ^ (w (greedyAltPerm w ⟨t, ht⟩)).natAbs := by
  rw [bwdPosState, dite_eq_right (not_le.mpr ht)]; dsimp only; rw [ite_eq_left hwt]

private theorem bwdPosState_neg_nn {d : Nat} (w : WordSig d) (hw : IsNonzeroWord w)
    (q : NegMono w Finset.univ) {t : Nat} (ht : t < d)
    (hwt : w (greedyAltPerm w ⟨t, ht⟩) < 0) (hpt1 : 0 ≤ greedyPrefix w (greedyAltPerm w) (t + 1)) :
    bwdPosState w hw q t =
      bwdPosState w hw q (t + 1) * 4 ^ (w (greedyAltPerm w ⟨t, ht⟩)).natAbs +
        (q ⟨greedyAltPerm w ⟨t, ht⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwt⟩⟩).val := by
  rw [bwdPosState, dite_eq_right (not_le.mpr ht)]; dsimp only
  rw [ite_eq_right (not_lt.mpr (le_of_lt hwt)), dite_eq_left hwt, ite_eq_left hpt1]

private theorem bwdPosState_neg_neg {d : Nat} (w : WordSig d) (hw : IsNonzeroWord w)
    (q : NegMono w Finset.univ) {t : Nat} (ht : t < d)
    (hwt : w (greedyAltPerm w ⟨t, ht⟩) < 0) (hpt1 : ¬ 0 ≤ greedyPrefix w (greedyAltPerm w) (t + 1)) :
    bwdPosState w hw q t =
      (q ⟨greedyAltPerm w ⟨t, ht⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwt⟩⟩).val /
        4 ^ (greedyPrefix w (greedyAltPerm w) (t + 1)).natAbs := by
  rw [bwdPosState, dite_eq_right (not_le.mpr ht)]; dsimp only
  rw [ite_eq_right (not_lt.mpr (le_of_lt hwt)), dite_eq_left hwt, ite_eq_right hpt1]

private theorem bwdPosState_lt {d : Nat} (w : WordSig d) (hw : IsNonzeroWord w)
    (q : NegMono w Finset.univ) :
    ∀ t ≤ d, 0 ≤ greedyPrefix w (greedyAltPerm w) t →
      bwdPosState w hw q t < 4 ^ (greedyPrefix w (greedyAltPerm w) t).natAbs := by
  intro t ht hpt
  induction hrem : d - t generalizing t with
  | zero =>
      have htd : t = d := by omega
      rw [bwdPosState, dite_eq_left (by omega)]
      positivity
  | succ m ih =>
      have htd : t < d := by omega
      set σ := greedyAltPerm w
      let ti : Fin d := ⟨t, htd⟩
      have hstep : greedyPrefix w σ (t + 1) = greedyPrefix w σ t + w (σ ti) :=
        greedyPrefix_succ w σ ti
      have hw0 := hw (σ ti)
      by_cases hwt : 0 < w (σ ti)
      · rw [bwdPosState_pos w hw q htd hwt]
        have hpt1_nn : 0 ≤ greedyPrefix w σ (t + 1) := by omega
        have hnext := ih (t + 1) (by omega) hpt1_nn (by omega)
        have hexp : (greedyPrefix w σ (t + 1)).natAbs =
            (greedyPrefix w σ t).natAbs + (w (σ ti)).natAbs := by omega
        rw [hexp, pow_add] at hnext
        exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr hnext
      · have hwt_neg : w (σ ti) < 0 := by omega
        by_cases hpt1 : 0 ≤ greedyPrefix w σ (t + 1)
        · rw [bwdPosState_neg_nn w hw q htd hwt_neg hpt1]
          have hnext := ih (t + 1) (by omega) hpt1 (by omega)
          have hexp : (greedyPrefix w σ t).natAbs =
              (greedyPrefix w σ (t + 1)).natAbs + (w (σ ti)).natAbs := by omega
          have hq_lt : (q ⟨σ ti, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwt_neg⟩⟩).val <
              4 ^ (w (σ ti)).natAbs := (q _).isLt
          rw [hexp, pow_add]
          have hmul : (bwdPosState w hw q (t + 1) + 1) * 4 ^ (w (σ ti)).natAbs ≤
              4 ^ (greedyPrefix w σ (t + 1)).natAbs * 4 ^ (w (σ ti)).natAbs :=
            Nat.mul_le_mul_right _ hnext
          linarith
        · rw [bwdPosState_neg_neg w hw q htd hwt_neg hpt1]
          have hq_lt : (q ⟨σ ti, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwt_neg⟩⟩).val <
              4 ^ (w (σ ti)).natAbs := (q _).isLt
          have hexp : (w (σ ti)).natAbs =
              (greedyPrefix w σ t).natAbs + (greedyPrefix w σ (t + 1)).natAbs := by omega
          have hq_exp : (q ⟨σ ti, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwt_neg⟩⟩).val <
              4 ^ (greedyPrefix w σ t).natAbs * 4 ^ (greedyPrefix w σ (t + 1)).natAbs := by
            calc (q ⟨σ ti, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwt_neg⟩⟩).val
                < 4 ^ (w (σ ti)).natAbs := hq_lt
              _ = 4 ^ (greedyPrefix w σ t).natAbs * 4 ^ (greedyPrefix w σ (t + 1)).natAbs := by
                  rw [hexp, pow_add]
          exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr hq_exp

private noncomputable def fwdNegState {d : Nat} (w : WordSig d) (_hw : IsNonzeroWord w)
    (q : NegMono w Finset.univ) : Nat → Nat
  | 0 => 0
  | t + 1 =>
      if ht : t < d then
        let σ := greedyAltPerm w
        let ti : Fin d := ⟨t, ht⟩
        let pt := greedyPrefix w σ t
        let pt1 := greedyPrefix w σ (t + 1)
        let wt := w (σ ti)
        if hwt_neg : wt < 0 then
          have hneg : σ ti ∈ negIndices w Finset.univ :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwt_neg⟩
          if 0 ≤ pt then
            (q ⟨σ ti, hneg⟩).val % 4 ^ pt1.natAbs
          else
            fwdNegState w _hw q t * 4 ^ wt.natAbs + (q ⟨σ ti, hneg⟩).val
        else
          fwdNegState w _hw q t / 4 ^ wt.natAbs
      else 0

private theorem fwdNegState_pos {d : Nat} (w : WordSig d) (hw : IsNonzeroWord w)
    (q : NegMono w Finset.univ) {t : Nat} (ht : t < d)
    (hwt : 0 < w (greedyAltPerm w ⟨t, ht⟩)) :
    fwdNegState w hw q (t + 1) =
      fwdNegState w hw q t / 4 ^ (w (greedyAltPerm w ⟨t, ht⟩)).natAbs := by
  rw [fwdNegState, dite_eq_left ht]
  dsimp only
  rw [dite_eq_right (not_lt.mpr (le_of_lt hwt))]

private theorem fwdNegState_neg_nn {d : Nat} (w : WordSig d) (hw : IsNonzeroWord w)
    (q : NegMono w Finset.univ) {t : Nat} (ht : t < d)
    (hwt : w (greedyAltPerm w ⟨t, ht⟩) < 0) (hpt : 0 ≤ greedyPrefix w (greedyAltPerm w) t) :
    fwdNegState w hw q (t + 1) =
      (q ⟨greedyAltPerm w ⟨t, ht⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwt⟩⟩).val %
        4 ^ (greedyPrefix w (greedyAltPerm w) (t + 1)).natAbs := by
  rw [fwdNegState, dite_eq_left ht]
  dsimp only
  rw [dite_eq_left hwt, ite_eq_left hpt]

private theorem fwdNegState_neg_neg {d : Nat} (w : WordSig d) (hw : IsNonzeroWord w)
    (q : NegMono w Finset.univ) {t : Nat} (ht : t < d)
    (hwt : w (greedyAltPerm w ⟨t, ht⟩) < 0) (hpt : ¬ 0 ≤ greedyPrefix w (greedyAltPerm w) t) :
    fwdNegState w hw q (t + 1) =
      fwdNegState w hw q t * 4 ^ (w (greedyAltPerm w ⟨t, ht⟩)).natAbs +
        (q ⟨greedyAltPerm w ⟨t, ht⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwt⟩⟩).val := by
  rw [fwdNegState, dite_eq_left ht]
  dsimp only
  rw [dite_eq_left hwt, ite_eq_right hpt]

private theorem fwdNegState_lt {d : Nat} (w : WordSig d) (hw : IsNonzeroWord w)
    (q : NegMono w Finset.univ) :
    ∀ t ≤ d, greedyPrefix w (greedyAltPerm w) t < 0 →
      fwdNegState w hw q t < 4 ^ (greedyPrefix w (greedyAltPerm w) t).natAbs := by
  intro t
  induction t with
  | zero => intro _ h; simp at h
  | succ t ih =>
      intro ht hpt1
      have htd : t < d := by omega
      set σ := greedyAltPerm w
      let ti : Fin d := ⟨t, htd⟩
      have hstep : greedyPrefix w σ (t + 1) = greedyPrefix w σ t + w (σ ti) :=
        greedyPrefix_succ w σ ti
      have hw0 := hw (σ ti)
      by_cases hwt : w (σ ti) < 0
      · by_cases hpt : 0 ≤ greedyPrefix w σ t
        · rw [fwdNegState_neg_nn w hw q htd hwt hpt]
          exact Nat.mod_lt _ (by positivity)
        · rw [fwdNegState_neg_neg w hw q htd hwt hpt]
          have hpt_neg : greedyPrefix w σ t < 0 := Int.lt_of_not_ge hpt
          have hprev := ih (by omega) hpt_neg
          have hq_lt : (q ⟨σ ti, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwt⟩⟩).val <
              4 ^ (w (σ ti)).natAbs := (q _).isLt
          have hexp : (greedyPrefix w σ (t + 1)).natAbs =
              (greedyPrefix w σ t).natAbs + (w (σ ti)).natAbs := by omega
          rw [hexp, pow_add]
          have hmul : (fwdNegState w hw q t + 1) * 4 ^ (w (σ ti)).natAbs ≤
              4 ^ (greedyPrefix w σ t).natAbs * 4 ^ (w (σ ti)).natAbs :=
            Nat.mul_le_mul_right _ hprev
          linarith
      · have hwt_pos : 0 < w (σ ti) := by omega
        rw [fwdNegState_pos w hw q htd hwt_pos]
        have hpt_neg : greedyPrefix w σ t < 0 := by omega
        have hprev := ih (by omega) hpt_neg
        have hexp : (greedyPrefix w σ t).natAbs =
            (greedyPrefix w σ (t + 1)).natAbs + (w (σ ti)).natAbs := by omega
        rw [hexp, pow_add] at hprev
        exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr hprev

private noncomputable def canonState {d : Nat} (w : WordSig d) (hw : IsNonzeroWord w)
    (q : NegMono w Finset.univ) (t : Nat) : Nat :=
  if 0 ≤ greedyPrefix w (greedyAltPerm w) t then bwdPosState w hw q t else fwdNegState w hw q t

private theorem canonState_lt {d : Nat} (w : WordSig d) (hw : IsNonzeroWord w)
    (q : NegMono w Finset.univ) (t : Nat) (ht : t ≤ d) :
    canonState w hw q t < 4 ^ (greedyPrefix w (greedyAltPerm w) t).natAbs := by
  unfold canonState
  by_cases hpt : 0 ≤ greedyPrefix w (greedyAltPerm w) t
  · rw [ite_eq_left hpt]; exact bwdPosState_lt w hw q t ht hpt
  · rw [ite_eq_right hpt]; exact fwdNegState_lt w hw q t ht (Int.lt_of_not_ge hpt)

private noncomputable def matchedPosMonoPerm {d : Nat} (w : WordSig d) (hw : IsNonzeroWord w)
    (q : NegMono w Finset.univ) : PosMono w Finset.univ := fun idx =>
  let σ := greedyAltPerm w
  let t : Fin d := σ.symm idx.1
  let pt := greedyPrefix w σ t.val
  let pt1 := greedyPrefix w σ (t.val + 1)
  if hpt : 0 ≤ pt then
    ⟨bwdPosState w hw q (t.val + 1) % 4 ^ (w (σ t)).natAbs, by
      have hcast : (w idx.1).natAbs = (w (σ t)).natAbs := by simp [t]
      rw [hcast]; exact Nat.mod_lt _ (by positivity)⟩
  else if hpt1 : pt1 < 0 then
    ⟨fwdNegState w hw q t.val % 4 ^ (w (σ t)).natAbs, by
      have hcast : (w idx.1).natAbs = (w (σ t)).natAbs := by simp [t]
      rw [hcast]; exact Nat.mod_lt _ (by positivity)⟩
  else
    ⟨fwdNegState w hw q t.val * 4 ^ pt1.natAbs + bwdPosState w hw q (t.val + 1), by
      have hcast : (w idx.1).natAbs = (w (σ t)).natAbs := by simp [t]
      have hw_pos : 0 < w (σ t) := by
        have h1 := (Finset.mem_filter.mp idx.2).2
        simpa [t] using h1
      rw [hcast]
      have hstep := greedyPrefix_succ w σ t
      have hpow : pt.natAbs + pt1.natAbs = (w (σ t)).natAbs := by
        dsimp only [pt, pt1] at *; omega
      have hlt1 : fwdNegState w hw q t.val < 4 ^ pt.natAbs :=
        fwdNegState_lt w hw q t.val (Nat.le_of_lt t.isLt) (Int.lt_of_not_ge hpt)
      have hlt2 : bwdPosState w hw q (t.val + 1) < 4 ^ pt1.natAbs :=
        bwdPosState_lt w hw q (t.val + 1) t.isLt (not_lt.mp hpt1)
      rw [← hpow, pow_add]; nlinarith⟩

private theorem matchedPosMonoPerm_pos_ge {d : Nat} (w : WordSig d) (hw : IsNonzeroWord w)
    (q : NegMono w Finset.univ) (t : Fin d) (hwt : 0 < w (greedyAltPerm w t))
    (hpt : 0 ≤ greedyPrefix w (greedyAltPerm w) t.val) :
    (matchedPosMonoPerm w hw q
      ⟨greedyAltPerm w t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwt⟩⟩).val =
      bwdPosState w hw q (t.val + 1) % 4 ^ (w (greedyAltPerm w t)).natAbs := by
  dsimp only [matchedPosMonoPerm]
  have hti : (greedyAltPerm w).symm (greedyAltPerm w t) = t := (greedyAltPerm w).symm_apply_apply t
  simp [hti, hpt]

private theorem matchedPosMonoPerm_neg_lt {d : Nat} (w : WordSig d) (hw : IsNonzeroWord w)
    (q : NegMono w Finset.univ) (t : Fin d) (hwt : 0 < w (greedyAltPerm w t))
    (hpt : ¬ 0 ≤ greedyPrefix w (greedyAltPerm w) t.val)
    (hpt1 : greedyPrefix w (greedyAltPerm w) (t.val + 1) < 0) :
    (matchedPosMonoPerm w hw q
      ⟨greedyAltPerm w t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwt⟩⟩).val =
      fwdNegState w hw q t.val % 4 ^ (w (greedyAltPerm w t)).natAbs := by
  dsimp only [matchedPosMonoPerm]
  have hti : (greedyAltPerm w).symm (greedyAltPerm w t) = t := (greedyAltPerm w).symm_apply_apply t
  simp [hti, hpt, hpt1]

private theorem matchedPosMonoPerm_neg_ge {d : Nat} (w : WordSig d) (hw : IsNonzeroWord w)
    (q : NegMono w Finset.univ) (t : Fin d) (hwt : 0 < w (greedyAltPerm w t))
    (hpt : ¬ 0 ≤ greedyPrefix w (greedyAltPerm w) t.val)
    (hpt1 : ¬ greedyPrefix w (greedyAltPerm w) (t.val + 1) < 0) :
    (matchedPosMonoPerm w hw q
      ⟨greedyAltPerm w t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwt⟩⟩).val =
      fwdNegState w hw q t.val * 4 ^ (greedyPrefix w (greedyAltPerm w) (t.val + 1)).natAbs +
        bwdPosState w hw q (t.val + 1) := by
  dsimp only [matchedPosMonoPerm]
  have hti : (greedyAltPerm w).symm (greedyAltPerm w t) = t := (greedyAltPerm w).symm_apply_apply t
  simp [hti, hpt, hpt1]

private theorem immStepIdx_val_of_cond {d : Nat} (w : WordSig d) (hw : IsNonzeroWord w)
    (t : Fin d) {i j : Nat} (hc : immStepCond w t i j) :
    (immStepIdx w t i j).val = immStepVal w t i j := by
  dsimp only [immStepIdx]
  refine Nat.mod_eq_of_lt ?_
  dsimp only [immStepCond, immStepVal] at hc ⊢
  set σ := greedyAltPerm w
  set pt := greedyPrefix w σ t.val
  set pt1 := greedyPrefix w σ (t.val + 1)
  set wt := w (σ t)
  have hstep : pt1 = pt + wt := greedyPrefix_succ w σ t
  have hw0 := hw (σ t)
  split_ifs at hc ⊢ with hpt hwt hpt1 hwt2 hpt12
  · exact Nat.mod_lt _ (by positivity)
  · exact Nat.mod_lt _ (by positivity)
  · have hpow : pt.natAbs + pt1.natAbs = wt.natAbs := by omega
    rw [← hpow, pow_add]; nlinarith [hc.1, hc.2]
  · exact Nat.mod_lt _ (by positivity)
  · exact Nat.mod_lt _ (by positivity)
  · have hpow : pt.natAbs + pt1.natAbs = wt.natAbs := by omega
    rw [← hpow, pow_add]; nlinarith [hc.1, hc.2]

private theorem optVarEval_immStepOptPos (F : Type) [CommSemiring F] {d : Nat}
    (w : WordSig d) (hw : IsNonzeroWord w)
    (t : Fin d) (i j : Fin (4 ^ greedyBound w)) :
    optVarEval (R := F) (immWordOptPos w hw) (immVar t i j) =
      open Classical in
      if immStepCond w t i.val j.val then
        MvPolynomial.X ⟨greedyAltPerm w t, immStepIdx w t i.val j.val⟩
      else 0 := by
  classical
  unfold optVarEval
  rw [immWordOptPos_immVar]
  dsimp only [immStepOptPos]
  split_ifs <;> rfl

private theorem immWordOptPos_path_eval (F : Type) [CommSemiring F] {d : Nat}
    (w : WordSig d) (hw : IsNonzeroWord w)
    (π : Fin (d + 1) → Fin (4 ^ greedyBound w)) :
    (∏ t : Fin d, optVarEval (R := F) (immWordOptPos w hw) (immVar t (π t.castSucc) (π t.succ))) =
      open Classical in
      if ∀ t : Fin d, immStepCond w t (π t.castSucc).val (π t.succ).val then
        ∏ t : Fin d, MvPolynomial.X
          (⟨greedyAltPerm w t, immStepIdx w t (π t.castSucc).val (π t.succ).val⟩ : WordVar w)
      else 0 := by
  classical
  by_cases hv : ∀ t : Fin d, immStepCond w t (π t.castSucc).val (π t.succ).val
  · rw [ite_eq_left hv]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [optVarEval_immStepOptPos, ite_eq_left (hv t)]
  · rw [ite_eq_right hv]
    push Not at hv
    obtain ⟨t, ht⟩ := hv
    refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
    rw [optVarEval_immStepOptPos, ite_eq_right ht]

private noncomputable def targetWordIdx {d : Nat} (w : WordSig d) (hw : IsNonzeroWord w)
    (p : PosMono w Finset.univ) (q : NegMono w Finset.univ) (t : Fin d) :
    Fin (4 ^ (w (greedyAltPerm w t)).natAbs) :=
  let i := greedyAltPerm w t
  if hp : i ∈ posIndices w Finset.univ then p ⟨i, hp⟩
  else
    have hn : i ∈ negIndices w Finset.univ :=
      (mem_pos_or_neg hw i).resolve_left hp
    q ⟨i, hn⟩

private theorem targetWordIdx_pos {d : Nat} (w : WordSig d) (hw : IsNonzeroWord w)
    (p : PosMono w Finset.univ) (q : NegMono w Finset.univ) {t : Fin d}
    (hwt : 0 < w (greedyAltPerm w t)) :
    (targetWordIdx w hw p q t).val =
      (p ⟨greedyAltPerm w t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwt⟩⟩).val := by
  have hp : greedyAltPerm w t ∈ posIndices w Finset.univ :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwt⟩
  dsimp only [targetWordIdx]
  rw [dite_eq_left hp]

private theorem targetWordIdx_neg {d : Nat} (w : WordSig d) (hw : IsNonzeroWord w)
    (p : PosMono w Finset.univ) (q : NegMono w Finset.univ) {t : Fin d}
    (hwt : w (greedyAltPerm w t) < 0) :
    (targetWordIdx w hw p q t).val =
      (q ⟨greedyAltPerm w t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwt⟩⟩).val := by
  have hp : greedyAltPerm w t ∉ posIndices w Finset.univ := fun h => by
    have := (Finset.mem_filter.mp h).2; omega
  dsimp only [targetWordIdx]
  rw [dite_eq_right hp]

private theorem posMono_val_eq {d : Nat} {w : WordSig d} {S : Finset (Fin d)}
    (p : PosMono w S) {i j : Fin d} (hij : i = j) (hi : i ∈ posIndices w S)
    (hj : j ∈ posIndices w S) : (p ⟨i, hi⟩).val = (p ⟨j, hj⟩).val := by
  subst hij; rfl

private theorem negMono_val_eq {d : Nat} {w : WordSig d} {S : Finset (Fin d)}
    (q : NegMono w S) {i j : Fin d} (hij : i = j) (hi : i ∈ negIndices w S)
    (hj : j ∈ negIndices w S) : (q ⟨i, hi⟩).val = (q ⟨j, hj⟩).val := by
  subst hij; rfl

private theorem prod_targetWordIdx_eq_combine (F : Type) [CommSemiring F] {d : Nat} (w : WordSig d)
    (hw : IsNonzeroWord w) (p : PosMono w Finset.univ) (q : NegMono w Finset.univ) :
    (∏ t : Fin d,
        (MvPolynomial.X (R := F) ⟨greedyAltPerm w t, targetWordIdx w hw p q t⟩)) =
      MvPolynomial.monomial (combineWordMono w Finset.univ p q) 1 := by
  classical
  have hX : ∀ t : Fin d,
      (MvPolynomial.X (R := F) ⟨greedyAltPerm w t, targetWordIdx w hw p q t⟩) =
        MvPolynomial.monomial (Finsupp.single (⟨greedyAltPerm w t, targetWordIdx w hw p q t⟩ :
          WordVar w) 1) 1 := fun _ => rfl
  simp_rw [hX]
  rw [← MvPolynomial.monomial_sum_one]
  refine congrArg (fun m => MvPolynomial.monomial m (1 : F)) ?_
  ext v
  rw [Finsupp.finsetSum_apply]
  simp only [combineWordMono, Finsupp.add_apply, posMonoExp_apply, negMonoExp_apply]
  let t₀ := (greedyAltPerm w).symm v.1
  rw [Finset.sum_eq_single t₀]
  · have hσ : greedyAltPerm w t₀ = v.1 := (greedyAltPerm w).apply_symm_apply v.1
    by_cases hp : v.1 ∈ posIndices w Finset.univ
    · have hn : v.1 ∉ negIndices w Finset.univ :=
        Finset.disjoint_left.mp (disjoint_posIndices_negIndices _ _) hp
      simp only [hp, hn, ↓reduceDIte, add_zero, Finsupp.single_apply]
      have htarg : targetWordIdx w hw p q t₀ =
          Fin.cast (by rw [hσ]) (p ⟨v.1, hp⟩) := by
        have hpos : 0 < w (greedyAltPerm w t₀) := by rw [hσ]; exact (Finset.mem_filter.mp hp).2
        refine Fin.ext ?_
        rw [targetWordIdx_pos w hw p q hpos, Fin.val_cast]
        exact posMono_val_eq p hσ _ hp
      rcases v with ⟨i, a⟩
      dsimp only [t₀] at hσ htarg ⊢
      by_cases hEq : p ⟨i, hp⟩ = a
      · have hmk : (⟨greedyAltPerm w t₀, targetWordIdx w hw p q t₀⟩ : WordVar w) = ⟨i, a⟩ :=
          Sigma.ext hσ ((Fin.heq_ext_iff (congrArg (fun k => 4 ^ (w k).natAbs) hσ)).mpr
            (by rw [htarg]; simp [hEq]))
        rw [ite_eq_left hmk, ite_eq_left hEq]
      · have hne : (⟨greedyAltPerm w t₀, targetWordIdx w hw p q t₀⟩ : WordVar w) ≠ ⟨i, a⟩ := fun h => by
          apply hEq
          refine Fin.ext ?_
          have hv1 := congrArg (fun u : WordVar w => u.2.val) h
          have hv2 : (targetWordIdx w hw p q t₀).val = (p ⟨i, hp⟩).val := by
            rw [htarg]; rfl
          exact hv2.symm.trans hv1
        rw [ite_eq_right hne, ite_eq_right hEq]
    · have hn : v.1 ∈ negIndices w Finset.univ :=
        (mem_pos_or_neg hw v.1).resolve_left hp
      simp only [hp, hn, ↓reduceDIte, zero_add, Finsupp.single_apply]
      have htarg : targetWordIdx w hw p q t₀ =
          Fin.cast (by rw [hσ]) (q ⟨v.1, hn⟩) := by
        have hneg : w (greedyAltPerm w t₀) < 0 := by rw [hσ]; exact (Finset.mem_filter.mp hn).2
        refine Fin.ext ?_
        rw [targetWordIdx_neg w hw p q hneg, Fin.val_cast]
        exact negMono_val_eq q hσ _ hn
      rcases v with ⟨i, a⟩
      dsimp only [t₀] at hσ htarg ⊢
      by_cases hEq : q ⟨i, hn⟩ = a
      · have hmk : (⟨greedyAltPerm w t₀, targetWordIdx w hw p q t₀⟩ : WordVar w) = ⟨i, a⟩ :=
          Sigma.ext hσ ((Fin.heq_ext_iff (congrArg (fun k => 4 ^ (w k).natAbs) hσ)).mpr
            (by rw [htarg]; simp [hEq]))
        rw [ite_eq_left hmk, ite_eq_left hEq]
      · have hne : (⟨greedyAltPerm w t₀, targetWordIdx w hw p q t₀⟩ : WordVar w) ≠ ⟨i, a⟩ := fun h => by
          apply hEq
          refine Fin.ext ?_
          have hv1 := congrArg (fun u : WordVar w => u.2.val) h
          have hv2 : (targetWordIdx w hw p q t₀).val = (q ⟨i, hn⟩).val := by
            rw [htarg]; rfl
          exact hv2.symm.trans hv1
        rw [ite_eq_right hne, ite_eq_right hEq]
  · intro t _ hne
    have hne_fst : greedyAltPerm w t ≠ v.1 := fun h =>
      hne ((greedyAltPerm w).symm_apply_eq.mpr h.symm).symm
    rw [Finsupp.single_apply, ite_eq_right (fun h => hne_fst (congrArg Sigma.fst h))]
  · intro hnot; exact absurd (Finset.mem_univ t₀) hnot

private theorem immWordPolyPermPos_path_term_coeff (F : Type) [CommSemiring F] {d : Nat}
    (w : WordSig d) (hw : IsNonzeroWord w)
    (p : PosMono w Finset.univ) (q : NegMono w Finset.univ)
    (π : Fin (d + 1) → Fin (4 ^ greedyBound w)) :
    (MvPolynomial.aeval (optVarEval (immWordOptPos w hw))
        (if IsIMMPath π then MvPolynomial.monomial (pathExp π) (1 : F) else 0)).coeff
          (combineWordMono w Finset.univ p q) =
      open Classical in
      if (π 0).val = 0 ∧ (π (Fin.last d)).val = 0 ∧
          (∀ t : Fin d, immStepCond w t (π t.castSucc).val (π t.succ).val ∧
            immStepIdx w t (π t.castSucc).val (π t.succ).val = targetWordIdx w hw p q t) then
        (1 : F)
      else 0 := by
  classical
  by_cases hpath : IsIMMPath π
  · rw [ite_eq_left hpath]
    have haev : MvPolynomial.aeval (optVarEval (R := F) (immWordOptPos w hw))
        (MvPolynomial.monomial (pathExp π) (1 : F)) =
        ∏ t : Fin d, optVarEval (immWordOptPos w hw) (immVar t (π t.castSucc) (π t.succ)) := by
      rw [← prod_genMat_eq_monomial F π, map_prod]
      refine Finset.prod_congr rfl fun t _ => by simp [genMat]
    rw [haev, immWordOptPos_path_eval]
    by_cases hval : ∀ t : Fin d, immStepCond w t (π t.castSucc).val (π t.succ).val
    · rw [ite_eq_left hval]
      by_cases hcond : (π 0).val = 0 ∧ (π (Fin.last d)).val = 0 ∧
          (∀ t : Fin d, immStepCond w t (π t.castSucc).val (π t.succ).val ∧
            immStepIdx w t (π t.castSucc).val (π t.succ).val = targetWordIdx w hw p q t)
      · rw [ite_eq_left hcond]
        have hprod_eq :
            (∏ t : Fin d, (MvPolynomial.X (R := F)
              ⟨greedyAltPerm w t, immStepIdx w t (π t.castSucc).val (π t.succ).val⟩)) =
              MvPolynomial.monomial (combineWordMono w Finset.univ p q) 1 := by
          rw [← prod_targetWordIdx_eq_combine F w hw p q]
          refine Finset.prod_congr rfl fun t _ => by rw [(hcond.2.2 t).2]
        rw [hprod_eq, MvPolynomial.coeff_monomial, ite_eq_left rfl]
      · rw [ite_eq_right hcond]
        have hprod_mono :
            (∏ t : Fin d, (MvPolynomial.X (R := F)
              ⟨greedyAltPerm w t, immStepIdx w t (π t.castSucc).val (π t.succ).val⟩)) =
              MvPolynomial.monomial (∑ t : Fin d, Finsupp.single
                (⟨greedyAltPerm w t, immStepIdx w t (π t.castSucc).val (π t.succ).val⟩ :
                  WordVar w) 1) 1 := by
          have hX : ∀ t : Fin d,
              (MvPolynomial.X (R := F)
                ⟨greedyAltPerm w t, immStepIdx w t (π t.castSucc).val (π t.succ).val⟩) =
                MvPolynomial.monomial (Finsupp.single
                  (⟨greedyAltPerm w t, immStepIdx w t (π t.castSucc).val (π t.succ).val⟩ :
                    WordVar w) 1) 1 := fun _ => rfl
          simp_rw [hX]
          rw [← MvPolynomial.monomial_sum_one]
        rw [hprod_mono, MvPolynomial.coeff_monomial]
        have hne_exp : (∑ t : Fin d, Finsupp.single
              (⟨greedyAltPerm w t, immStepIdx w t (π t.castSucc).val (π t.succ).val⟩ :
                WordVar w) 1) ≠ combineWordMono w Finset.univ p q := by
          intro heq
          apply hcond
          refine ⟨by rw [hpath.1]; rfl, by rw [hpath.2]; rfl, fun t => ⟨hval t, ?_⟩⟩
          let vt : WordVar w :=
            ⟨greedyAltPerm w t, immStepIdx w t (π t.castSucc).val (π t.succ).val⟩
          have hpt := congrArg (fun m : WordVar w →₀ Nat => m vt) heq
          have hlhs : (∑ t' : Fin d, Finsupp.single
              (⟨greedyAltPerm w t', immStepIdx w t' (π t'.castSucc).val (π t'.succ).val⟩ :
                WordVar w) 1) vt = 1 := by
            rw [Finsupp.finsetSum_apply, Finset.sum_eq_single t]
            · simp [vt]
            · intro t' _ ht'
              have hne_fst : greedyAltPerm w t' ≠ greedyAltPerm w t := fun h =>
                ht' ((greedyAltPerm w).injective h)
              rw [Finsupp.single_apply, ite_eq_right (fun h => hne_fst (congrArg Sigma.fst h))]
            · intro hnot; exact absurd (Finset.mem_univ t) hnot
          rw [hlhs] at hpt
          have hcomb : combineWordMono w Finset.univ p q vt =
              if immStepIdx w t (π t.castSucc).val (π t.succ).val =
                targetWordIdx w hw p q t then 1 else 0 := by
            simp only [combineWordMono, Finsupp.add_apply, posMonoExp_apply, negMonoExp_apply, vt]
            by_cases hpos : greedyAltPerm w t ∈ posIndices w Finset.univ
            · have hneg : greedyAltPerm w t ∉ negIndices w Finset.univ :=
                Finset.disjoint_left.mp (disjoint_posIndices_negIndices _ _) hpos
              have hwp : 0 < w (greedyAltPerm w t) := (Finset.mem_filter.mp hpos).2
              simp only [hpos, hneg, ↓reduceDIte, add_zero]
              by_cases he : p ⟨greedyAltPerm w t, hpos⟩ =
                  immStepIdx w t (π t.castSucc).val (π t.succ).val
              · have he' : immStepIdx w t (π t.castSucc).val (π t.succ).val =
                    targetWordIdx w hw p q t :=
                  Fin.ext (by rw [targetWordIdx_pos w hw p q hwp, he])
                rw [ite_eq_left he, ite_eq_left he']
              · have he' : immStepIdx w t (π t.castSucc).val (π t.succ).val ≠
                    targetWordIdx w hw p q t := fun h => by
                  apply he; refine Fin.ext ?_
                  rw [← targetWordIdx_pos w hw p q hwp, h]
                rw [ite_eq_right he, ite_eq_right he']
            · have hneg : greedyAltPerm w t ∈ negIndices w Finset.univ :=
                (mem_pos_or_neg hw (greedyAltPerm w t)).resolve_left hpos
              have hwn : w (greedyAltPerm w t) < 0 := (Finset.mem_filter.mp hneg).2
              simp only [hpos, hneg, ↓reduceDIte, zero_add]
              by_cases he : q ⟨greedyAltPerm w t, hneg⟩ =
                  immStepIdx w t (π t.castSucc).val (π t.succ).val
              · have he' : immStepIdx w t (π t.castSucc).val (π t.succ).val =
                    targetWordIdx w hw p q t :=
                  Fin.ext (by rw [targetWordIdx_neg w hw p q hwn, he])
                rw [ite_eq_left he, ite_eq_left he']
              · have he' : immStepIdx w t (π t.castSucc).val (π t.succ).val ≠
                    targetWordIdx w hw p q t := fun h => by
                  apply he; refine Fin.ext ?_
                  rw [← targetWordIdx_neg w hw p q hwn, h]
                rw [ite_eq_right he, ite_eq_right he']
          rw [hcomb] at hpt
          by_contra hne
          rw [ite_eq_right hne] at hpt
          omega
        rw [ite_eq_right hne_exp]
    · rw [ite_eq_right hval, ite_eq_right (fun hcond => hval fun t => (hcond.2.2 t).1)]
      simp [AddMonoidAlgebra.coeff_zero]
  · rw [ite_eq_right hpath, map_zero,
      ite_eq_right (fun hcond => hpath ⟨Fin.ext hcond.1, Fin.ext hcond.2.1⟩)]
    simp [AddMonoidAlgebra.coeff_zero]

private theorem immWordPolyPermPos_unique_path {d : Nat} (w : WordSig d) (hw : IsNonzeroWord w)
    (hsum : 0 ≤ signedWeight w Finset.univ) (q₁ q₂ : NegMono w Finset.univ)
    (π : Fin (d + 1) → Fin (4 ^ greedyBound w)) :
    ((π 0).val = 0 ∧ (π (Fin.last d)).val = 0 ∧
      ∀ t : Fin d, immStepCond w t (π t.castSucc).val (π t.succ).val ∧
        immStepIdx w t (π t.castSucc).val (π t.succ).val =
          targetWordIdx w hw (matchedPosMonoPerm w hw q₁) q₂ t) ↔
      (q₁ = q₂ ∧ ∀ t ≤ d, ∃ ht : t < d + 1, (π ⟨t, ht⟩).val = canonState w hw q₁ t) := by
  set σ := greedyAltPerm w
  constructor
  · rintro ⟨h0, hd, hst⟩
    have hpass1_neg : ∀ (t : Nat) (ht : t ≤ d), greedyPrefix w σ t < 0 →
        (π ⟨t, Nat.lt_succ_of_le ht⟩).val = fwdNegState w hw q₁ t := by
      intro t ht hpt_neg
      induction hrem : d - t generalizing t with
      | zero =>
          have htd : t = d := by omega
          rw [htd, greedyPrefix_all] at hpt_neg
          omega
      | succ rem ih =>
          have htd : t < d := by omega
          let ti : Fin d := ⟨t, htd⟩
          obtain ⟨hc, hidx⟩ := hst ti
          have hval := immStepIdx_val_of_cond w hw ti hc
          have heq_v : immStepVal w ti (π ti.castSucc).val (π ti.succ).val =
              (targetWordIdx w hw (matchedPosMonoPerm w hw q₁) q₂ ti).val := by
            rw [← hval]; exact congrArg Fin.val hidx
          have hstep : greedyPrefix w σ (t + 1) = greedyPrefix w σ t + w (σ ti) :=
            greedyPrefix_succ w σ ti
          have hw0 := hw (σ ti)
          dsimp only [immStepCond] at hc
          dsimp only [immStepVal] at heq_v
          rw [ite_eq_right (not_le.mpr hpt_neg)] at hc heq_v
          by_cases hwt_neg : w (σ ti) < 0
          · rw [ite_eq_left hwt_neg] at hc heq_v
            have hpt1_neg : greedyPrefix w σ (t + 1) < 0 := by omega
            have hnext : (π ti.succ).val = fwdNegState w hw q₁ (t + 1) :=
              ih (t + 1) (by omega) hpt1_neg (by omega)
            have hf_step := fwdNegState_neg_neg w hw q₁ htd hwt_neg (not_le.mpr hpt_neg)
            have hqlt : (q₁ ⟨σ ti, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwt_neg⟩⟩).val <
                4 ^ (w (σ ti)).natAbs := (q₁ _).isLt
            calc (π ⟨t, Nat.lt_succ_of_le ht⟩).val
                = (π ti.succ).val / 4 ^ (w (σ ti)).natAbs := hc.2.symm
              _ = fwdNegState w hw q₁ (t + 1) / 4 ^ (w (σ ti)).natAbs := by rw [hnext]
              _ = fwdNegState w hw q₁ t := by
                  rw [hf_step, Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity),
                    Nat.div_eq_of_lt hqlt, zero_add]
          · have hwt_pos : 0 < w (σ ti) := by omega
            rw [ite_eq_right hwt_neg] at hc heq_v
            have hmp : (targetWordIdx w hw (matchedPosMonoPerm w hw q₁) q₂ ti).val =
                (matchedPosMonoPerm w hw q₁ ⟨σ ti,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwt_pos⟩⟩).val :=
              targetWordIdx_pos w hw (matchedPosMonoPerm w hw q₁) q₂ hwt_pos
            rw [hmp] at heq_v
            by_cases hpt1_neg : greedyPrefix w σ (t + 1) < 0
            · rw [ite_eq_left hpt1_neg] at hc heq_v
              have hnext : (π ti.succ).val = fwdNegState w hw q₁ (t + 1) :=
                ih (t + 1) (by omega) hpt1_neg (by omega)
              have hf_step := fwdNegState_pos w hw q₁ htd hwt_pos
              rw [matchedPosMonoPerm_neg_lt w hw q₁ ti hwt_pos (not_le.mpr hpt_neg) hpt1_neg]
                at heq_v
              have hdiv_eq : (π ti.castSucc).val / 4 ^ (w (σ ti)).natAbs =
                  fwdNegState w hw q₁ t / 4 ^ (w (σ ti)).natAbs := by
                rw [hc.2, hnext, hf_step]
              have hd1 := Nat.div_add_mod (π ti.castSucc).val (4 ^ (w (σ ti)).natAbs)
              have hd2 := Nat.div_add_mod (fwdNegState w hw q₁ t) (4 ^ (w (σ ti)).natAbs)
              rw [hdiv_eq, heq_v] at hd1
              exact hd1.symm.trans hd2
            · rw [ite_eq_right hpt1_neg] at hc heq_v
              rw [matchedPosMonoPerm_neg_ge w hw q₁ ti hwt_pos (not_le.mpr hpt_neg) hpt1_neg]
                at heq_v
              have hdiv_eq : (fwdNegState w hw q₁ t * 4 ^ (greedyPrefix w σ (t + 1)).natAbs +
                  bwdPosState w hw q₁ (t + 1)) / 4 ^ (greedyPrefix w σ (t + 1)).natAbs =
                  fwdNegState w hw q₁ t := by
                have hlt := bwdPosState_lt w hw q₁ (t + 1) (by omega) (not_lt.mp hpt1_neg)
                rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity),
                  Nat.div_eq_of_lt hlt, zero_add]
              have hdiv_lhs : ((π ti.castSucc).val * 4 ^ (greedyPrefix w σ (t + 1)).natAbs +
                  (π ti.succ).val) / 4 ^ (greedyPrefix w σ (t + 1)).natAbs =
                  (π ti.castSucc).val := by
                rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity),
                  Nat.div_eq_of_lt hc.2, zero_add]
              change (π ti.castSucc).val = fwdNegState w hw q₁ t
              rw [← hdiv_lhs, heq_v, hdiv_eq]
    have hpass2_pos : ∀ (t : Nat) (ht : t ≤ d), 0 ≤ greedyPrefix w σ t →
        (π ⟨t, Nat.lt_succ_of_le ht⟩).val = bwdPosState w hw q₁ t := by
      intro t
      induction t with
      | zero =>
          intro _ _
          have hb0 : bwdPosState w hw q₁ 0 = 0 := by
            have hlt := bwdPosState_lt w hw q₁ 0 (Nat.zero_le d) (by simp)
            simp at hlt; omega
          simpa [hb0] using h0
      | succ t ih =>
          intro htd hpt1_nn
          let ti : Fin d := ⟨t, by omega⟩
          obtain ⟨hc, hidx⟩ := hst ti
          have hval := immStepIdx_val_of_cond w hw ti hc
          have heq_v : immStepVal w ti (π ti.castSucc).val (π ti.succ).val =
              (targetWordIdx w hw (matchedPosMonoPerm w hw q₁) q₂ ti).val := by
            rw [← hval]; exact congrArg Fin.val hidx
          have hstep : greedyPrefix w σ (t + 1) = greedyPrefix w σ t + w (σ ti) :=
            greedyPrefix_succ w σ ti
          have hw0 := hw (σ ti)
          by_cases hpt_nn : 0 ≤ greedyPrefix w σ t
          · have hprev := ih (Nat.le_of_lt htd) hpt_nn
            dsimp only [immStepCond] at hc
            dsimp only [immStepVal] at heq_v
            rw [ite_eq_left hpt_nn] at hc heq_v
            by_cases hwt_pos : 0 < w (σ ti)
            · rw [ite_eq_left hwt_pos] at hc heq_v
              have hmp : (targetWordIdx w hw (matchedPosMonoPerm w hw q₁) q₂ ti).val =
                  (matchedPosMonoPerm w hw q₁ ⟨σ ti,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwt_pos⟩⟩).val :=
                targetWordIdx_pos w hw (matchedPosMonoPerm w hw q₁) q₂ hwt_pos
              rw [hmp, matchedPosMonoPerm_pos_ge w hw q₁ ti hwt_pos hpt_nn] at heq_v
              have hb_step := bwdPosState_pos w hw q₁ ti.isLt hwt_pos
              have hdiv_eq : (π ti.succ).val / 4 ^ (w (σ ti)).natAbs =
                  bwdPosState w hw q₁ (t + 1) / 4 ^ (w (σ ti)).natAbs := by
                rw [hc.2, ← hb_step]; exact hprev
              have hd1 := Nat.div_add_mod (π ti.succ).val (4 ^ (w (σ ti)).natAbs)
              have hd2 := Nat.div_add_mod (bwdPosState w hw q₁ (t + 1)) (4 ^ (w (σ ti)).natAbs)
              rw [hdiv_eq, heq_v] at hd1
              exact hd1.symm.trans hd2
            · have hwt_neg : w (σ ti) < 0 := by omega
              rw [ite_eq_right hwt_pos, ite_eq_left hpt1_nn] at hc heq_v
              have hb_step := bwdPosState_neg_nn w hw q₁ ti.isLt hwt_neg hpt1_nn
              have hqlt : (q₁ ⟨σ ti, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwt_neg⟩⟩).val <
                  4 ^ (w (σ ti)).natAbs := (q₁ _).isLt
              calc (π ⟨t + 1, Nat.lt_succ_of_le htd⟩).val
                  = (π ti.castSucc).val / 4 ^ (w (σ ti)).natAbs := hc.2.symm
                _ = bwdPosState w hw q₁ t / 4 ^ (w (σ ti)).natAbs := by rw [← hprev]; rfl
                _ = bwdPosState w hw q₁ (t + 1) := by
                    rw [hb_step, Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity),
                      Nat.div_eq_of_lt hqlt, zero_add]
          · have hwt_pos : 0 < w (σ ti) := by omega
            dsimp only [immStepCond] at hc
            dsimp only [immStepVal] at heq_v
            rw [ite_eq_right hpt_nn, ite_eq_right (not_lt.mpr (le_of_lt hwt_pos)),
              ite_eq_right (not_lt.mpr hpt1_nn)] at hc heq_v
            have hmp : (targetWordIdx w hw (matchedPosMonoPerm w hw q₁) q₂ ti).val =
                (matchedPosMonoPerm w hw q₁ ⟨σ ti,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwt_pos⟩⟩).val :=
              targetWordIdx_pos w hw (matchedPosMonoPerm w hw q₁) q₂ hwt_pos
            rw [hmp, matchedPosMonoPerm_neg_ge w hw q₁ ti hwt_pos hpt_nn (not_lt.mpr hpt1_nn)]
              at heq_v
            have hmod_lhs : ((π ti.castSucc).val * 4 ^ (greedyPrefix w σ (t + 1)).natAbs +
                (π ti.succ).val) % 4 ^ (greedyPrefix w σ (t + 1)).natAbs = (π ti.succ).val := by
              rw [Nat.add_comm, Nat.add_mul_mod_self_right]
              exact Nat.mod_eq_of_lt hc.2
            have hmod_rhs : (fwdNegState w hw q₁ t * 4 ^ (greedyPrefix w σ (t + 1)).natAbs +
                bwdPosState w hw q₁ (t + 1)) % 4 ^ (greedyPrefix w σ (t + 1)).natAbs =
                bwdPosState w hw q₁ (t + 1) := by
              rw [Nat.add_comm, Nat.add_mul_mod_self_right]
              exact Nat.mod_eq_of_lt (bwdPosState_lt w hw q₁ (t + 1) htd hpt1_nn)
            change (π ti.succ).val = bwdPosState w hw q₁ (t + 1)
            rw [← hmod_lhs, heq_v, hmod_rhs]
    have hq_eq : q₁ = q₂ := by
      ext idx
      let ti : Fin d := σ.symm idx.1
      have hσti : σ ti = idx.1 := σ.apply_symm_apply idx.1
      have hwt_neg : w (σ ti) < 0 := by rw [hσti]; exact (Finset.mem_filter.mp idx.2).2
      obtain ⟨hc, hidx⟩ := hst ti
      have hval := immStepIdx_val_of_cond w hw ti hc
      have heq_v : immStepVal w ti (π ti.castSucc).val (π ti.succ).val =
          (targetWordIdx w hw (matchedPosMonoPerm w hw q₁) q₂ ti).val := by
        rw [← hval]; exact congrArg Fin.val hidx
      have hneg_t : (targetWordIdx w hw (matchedPosMonoPerm w hw q₁) q₂ ti).val =
          (q₂ ⟨σ ti, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwt_neg⟩⟩).val :=
        targetWordIdx_neg w hw (matchedPosMonoPerm w hw q₁) q₂ hwt_neg
      rw [hneg_t] at heq_v
      have hsub : idx = ⟨σ ti, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwt_neg⟩⟩ :=
        Subtype.ext hσti.symm
      rw [hsub, ← heq_v]
      symm
      by_cases hpt_nn : 0 ≤ greedyPrefix w σ ti.val
      · have hpi := hpass2_pos ti.val (Nat.le_of_lt ti.isLt) hpt_nn
        dsimp only [immStepVal]
        rw [ite_eq_left hpt_nn, ite_eq_right (not_lt.mpr (le_of_lt hwt_neg))]
        by_cases hpt1_nn : 0 ≤ greedyPrefix w σ (ti.val + 1)
        · rw [ite_eq_left hpt1_nn]
          have hb_step := bwdPosState_neg_nn w hw q₁ ti.isLt hwt_neg hpt1_nn
          have hqlt : (q₁ ⟨σ ti, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwt_neg⟩⟩).val <
              4 ^ (w (σ ti)).natAbs := (q₁ _).isLt
          rw [show (π ti.castSucc).val = bwdPosState w hw q₁ ti.val from hpi, hb_step,
            Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hqlt]
        · rw [ite_eq_right hpt1_nn]
          have hpt1_neg : greedyPrefix w σ (ti.val + 1) < 0 := Int.lt_of_not_ge hpt1_nn
          have hpi1 := hpass1_neg (ti.val + 1) ti.isLt hpt1_neg
          have hb_step := bwdPosState_neg_neg w hw q₁ ti.isLt hwt_neg hpt1_nn
          have hf_step := fwdNegState_neg_nn w hw q₁ ti.isLt hwt_neg hpt_nn
          rw [show (π ti.castSucc).val = bwdPosState w hw q₁ ti.val from hpi,
            show (π ti.succ).val = fwdNegState w hw q₁ (ti.val + 1) from hpi1,
            hb_step, hf_step, Nat.mul_comm]
          exact Nat.div_add_mod _ _
      · have hpt_neg : greedyPrefix w σ ti.val < 0 := Int.lt_of_not_ge hpt_nn
        have hstep := greedyPrefix_succ w σ ti
        have hpt1_neg : greedyPrefix w σ (ti.val + 1) < 0 := by omega
        have hpi1 := hpass1_neg (ti.val + 1) ti.isLt hpt1_neg
        dsimp only [immStepVal]
        rw [ite_eq_right hpt_nn, ite_eq_left hwt_neg]
        have hf_step := fwdNegState_neg_neg w hw q₁ ti.isLt hwt_neg hpt_nn
        have hqlt : (q₁ ⟨σ ti, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwt_neg⟩⟩).val <
            4 ^ (w (σ ti)).natAbs := (q₁ _).isLt
        rw [show (π ti.succ).val = fwdNegState w hw q₁ (ti.val + 1) from hpi1, hf_step,
          Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hqlt]
    refine ⟨hq_eq, fun t ht => ⟨Nat.lt_succ_of_le ht, ?_⟩⟩
    unfold canonState
    by_cases hpt : 0 ≤ greedyPrefix w σ t
    · rw [ite_eq_left hpt]; exact hpass2_pos t ht hpt
    · rw [ite_eq_right hpt]; exact hpass1_neg t ht (Int.lt_of_not_ge hpt)
  · rintro ⟨rfl, hst⟩
    have h0 : (π 0).val = 0 := by
      obtain ⟨ht0, he0⟩ := hst 0 (Nat.zero_le d)
      have hc0 : canonState w hw q₁ 0 = 0 := by
        have hlt := bwdPosState_lt w hw q₁ 0 (Nat.zero_le d) (by simp)
        unfold canonState; rw [ite_eq_left (by simp)]
        simp at hlt; omega
      simpa [hc0] using he0
    have hd : (π (Fin.last d)).val = 0 := by
      obtain ⟨htd, hed⟩ := hst d le_rfl
      have hcd : canonState w hw q₁ d = 0 := by
        have hpd : 0 ≤ greedyPrefix w σ d := by rw [greedyPrefix_all]; exact hsum
        unfold canonState
        rw [ite_eq_left hpd, bwdPosState, dite_eq_left le_rfl]
      exact (congrArg (fun k => (π k).val) (Fin.ext rfl) : (π (Fin.last d)).val =
        (π ⟨d, htd⟩).val).trans (hed.trans hcd)
    refine ⟨h0, hd, fun t => ?_⟩
    obtain ⟨ht, het⟩ := hst t.val (Nat.le_of_lt t.isLt)
    obtain ⟨ht1, het1⟩ := hst (t.val + 1) t.isLt
    have hec : (π t.castSucc).val = canonState w hw q₁ t.val :=
      (congrArg (fun k => (π k).val) (Fin.ext rfl)).trans het
    have hes : (π t.succ).val = canonState w hw q₁ (t.val + 1) :=
      (congrArg (fun k => (π k).val) (Fin.ext rfl)).trans het1
    have hstep := greedyPrefix_succ w σ t
    have hw0 := hw (σ t)
    have hcond : immStepCond w t (π t.castSucc).val (π t.succ).val := by
      rw [hec, hes]
      unfold immStepCond canonState
      by_cases hpt : 0 ≤ greedyPrefix w σ t.val
      · rw [ite_eq_left hpt, ite_eq_left hpt]
        by_cases hwt : 0 < w (σ t)
        · have hpt1 : 0 ≤ greedyPrefix w σ (t.val + 1) := by omega
          rw [ite_eq_left hwt, ite_eq_left hpt1]
          refine ⟨bwdPosState_lt w hw q₁ t.val (Nat.le_of_lt t.isLt) hpt, ?_⟩
          rw [bwdPosState_pos w hw q₁ t.isLt hwt]
        · have hwt_neg : w (σ t) < 0 := by omega
          rw [ite_eq_right hwt]
          by_cases hpt1 : 0 ≤ greedyPrefix w σ (t.val + 1)
          · rw [ite_eq_left hpt1, ite_eq_left hpt1]
            refine ⟨bwdPosState_lt w hw q₁ (t.val + 1) t.isLt hpt1, ?_⟩
            rw [bwdPosState_neg_nn w hw q₁ t.isLt hwt_neg hpt1]
            have hqlt : (q₁ ⟨σ t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwt_neg⟩⟩).val <
                4 ^ (w (σ t)).natAbs := (q₁ _).isLt
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity),
              Nat.div_eq_of_lt hqlt, zero_add]
          · rw [ite_eq_right hpt1, ite_eq_right hpt1]
            exact ⟨bwdPosState_lt w hw q₁ t.val (Nat.le_of_lt t.isLt) hpt,
              fwdNegState_lt w hw q₁ (t.val + 1) t.isLt (Int.lt_of_not_ge hpt1)⟩
      · rw [ite_eq_right hpt, ite_eq_right hpt]
        by_cases hwt : w (σ t) < 0
        · have hpt1 : ¬ (0 ≤ greedyPrefix w σ (t.val + 1)) := by omega
          rw [ite_eq_left hwt, ite_eq_right hpt1]
          refine ⟨fwdNegState_lt w hw q₁ t.val (Nat.le_of_lt t.isLt) (Int.lt_of_not_ge hpt), ?_⟩
          rw [fwdNegState_neg_neg w hw q₁ t.isLt hwt hpt]
          have hqlt : (q₁ ⟨σ t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwt⟩⟩).val <
              4 ^ (w (σ t)).natAbs := (q₁ _).isLt
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity),
            Nat.div_eq_of_lt hqlt, zero_add]
        · have hwt_pos : 0 < w (σ t) := by omega
          rw [ite_eq_right hwt]
          by_cases hpt1 : greedyPrefix w σ (t.val + 1) < 0
          · rw [ite_eq_left hpt1, ite_eq_right (not_le.mpr hpt1)]
            refine ⟨fwdNegState_lt w hw q₁ (t.val + 1) t.isLt hpt1, ?_⟩
            rw [fwdNegState_pos w hw q₁ t.isLt hwt_pos]
          · rw [ite_eq_right hpt1, ite_eq_left (not_lt.mp hpt1)]
            exact ⟨fwdNegState_lt w hw q₁ t.val (Nat.le_of_lt t.isLt) (Int.lt_of_not_ge hpt),
              bwdPosState_lt w hw q₁ (t.val + 1) t.isLt (not_lt.mp hpt1)⟩
    refine ⟨hcond, Fin.ext ?_⟩
    rw [immStepIdx_val_of_cond w hw t hcond, hec, hes]
    unfold immStepVal canonState
    by_cases hpt : 0 ≤ greedyPrefix w σ t.val
    · rw [ite_eq_left hpt, ite_eq_left hpt]
      by_cases hwt : 0 < w (σ t)
      · have hpt1 : 0 ≤ greedyPrefix w σ (t.val + 1) := by omega
        rw [ite_eq_left hwt, ite_eq_left hpt1,
          targetWordIdx_pos w hw (matchedPosMonoPerm w hw q₁) q₁ hwt]
        exact (matchedPosMonoPerm_pos_ge w hw q₁ t hwt hpt).symm
      · have hwt_neg : w (σ t) < 0 := by omega
        rw [ite_eq_right hwt, targetWordIdx_neg w hw (matchedPosMonoPerm w hw q₁) q₁ hwt_neg]
        by_cases hpt1 : 0 ≤ greedyPrefix w σ (t.val + 1)
        · rw [ite_eq_left hpt1, bwdPosState_neg_nn w hw q₁ t.isLt hwt_neg hpt1]
          have hqlt : (q₁ ⟨σ t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwt_neg⟩⟩).val <
              4 ^ (w (σ t)).natAbs := (q₁ _).isLt
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hqlt]
        · rw [ite_eq_right hpt1, ite_eq_right hpt1,
            bwdPosState_neg_neg w hw q₁ t.isLt hwt_neg hpt1,
            fwdNegState_neg_nn w hw q₁ t.isLt hwt_neg hpt, Nat.mul_comm]
          exact Nat.div_add_mod _ _
    · rw [ite_eq_right hpt, ite_eq_right hpt]
      by_cases hwt : w (σ t) < 0
      · have hpt1 : ¬ (0 ≤ greedyPrefix w σ (t.val + 1)) := by omega
        rw [ite_eq_left hwt, ite_eq_right hpt1,
          targetWordIdx_neg w hw (matchedPosMonoPerm w hw q₁) q₁ hwt,
          fwdNegState_neg_neg w hw q₁ t.isLt hwt hpt]
        have hqlt : (q₁ ⟨σ t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwt⟩⟩).val <
            4 ^ (w (σ t)).natAbs := (q₁ _).isLt
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hqlt]
      · have hwt_pos : 0 < w (σ t) := by omega
        rw [ite_eq_right hwt, targetWordIdx_pos w hw (matchedPosMonoPerm w hw q₁) q₁ hwt_pos]
        by_cases hpt1 : greedyPrefix w σ (t.val + 1) < 0
        · rw [ite_eq_left hpt1]
          exact (matchedPosMonoPerm_neg_lt w hw q₁ t hwt_pos hpt hpt1).symm
        · rw [ite_eq_right hpt1, ite_eq_left (not_lt.mp hpt1)]
          exact (matchedPosMonoPerm_neg_ge w hw q₁ t hwt_pos hpt hpt1).symm

/-- Key `NegMono × NegMono` identity submatrix for `immWordPolyPermPos` when
`0 ≤ signedWeight w Finset.univ`. -/
theorem immWordPolyPermPos_matched_submatrix_eq_one (F : Type) [CommSemiring F] {d : Nat}
    (w : WordSig d) (hw : IsNonzeroWord w) (hsum : 0 ≤ signedWeight w Finset.univ) :
    (imbalPDMatrix w Finset.univ (immWordPolyPermPos F w hw)).submatrix
      (matchedPosMonoPerm w hw) id =
      (1 : Matrix (NegMono w Finset.univ) (NegMono w Finset.univ) F) := by
  classical
  ext q₁ q₂
  simp only [Matrix.submatrix_apply, id_eq, imbalPDMatrix, Matrix.of_apply, Matrix.one_apply]
  unfold immWordPolyPermPos
  rw [immPoly_eq_sum_paths, map_sum, MvPolynomial.coeff_sum]
  simp_rw [immWordPolyPermPos_path_term_coeff F w hw (matchedPosMonoPerm w hw q₁) q₂]
  simp_rw [immWordPolyPermPos_unique_path w hw hsum q₁ q₂]
  by_cases hq : q₁ = q₂
  · subst hq
    let π₀ : Fin (d + 1) → Fin (4 ^ greedyBound w) := fun k =>
      ⟨canonState w hw q₁ k.val, (canonState_lt w hw q₁ k.val (Nat.le_of_lt_succ k.isLt)).trans_le
        (Nat.pow_le_pow_right (by norm_num)
          (greedyPrefix_natAbs_le hw k.val (Nat.le_of_lt_succ k.isLt)))⟩
    rw [Finset.sum_eq_single π₀]
    · rw [ite_eq_left ⟨rfl, fun t ht => ⟨Nat.lt_succ_of_le ht, rfl⟩⟩, ite_eq_left rfl]
    · intro π _ hne
      rw [ite_eq_right]
      rintro ⟨_, hst⟩
      apply hne
      funext k
      obtain ⟨_, hek⟩ := hst k.val (Nat.le_of_lt_succ k.isLt)
      exact Fin.ext (hek.trans rfl)
    · intro hnot; exact absurd (Finset.mem_univ π₀) hnot
  · rw [ite_eq_right hq]
    refine Finset.sum_eq_zero fun π _ => ?_
    exact ite_eq_right fun h => hq h.1

private theorem immPoly_cast_rename (F : Type) [CommSemiring F] {d K₁ K₂ : Nat} (hK : K₁ = K₂) :
    MvPolynomial.rename (Fin.cast (by rw [hK])) (immPoly F (4 ^ K₁) d) =
      immPoly F (4 ^ K₂) d := by
  subst hK; simp

private theorem immWordPolyPerm_eq_rename_negate (F : Type) [CommSemiring F] {d : Nat}
    {w : WordSig d} (hw : IsNonzeroWord w) (hneg : ¬ (0 ≤ signedWeight w Finset.univ)) :
    immWordPolyPerm F w hw =
      MvPolynomial.rename (negWordVarEquiv w).symm
        (immWordPolyPermPos F (negateWord w) (negateWord_isNonzero hw)) := by
  have hgb_eq : greedyBound (negateWord w) = greedyBound w := by
    simp [greedyBound, greedyMaxEntry, negateWord, signedWeight_negateWord, Int.natAbs_neg]
  let hfin : d * (4 ^ greedyBound (negateWord w) * 4 ^ greedyBound (negateWord w)) =
      d * (4 ^ greedyBound w * 4 ^ greedyBound w) := by rw [hgb_eq]
  have hcast_id : ∀ v : Fin (d * (4 ^ greedyBound (negateWord w) * 4 ^ greedyBound (negateWord w))),
      Fin.cast (by simp [greedyBound, greedyMaxEntry, negateWord, signedWeight_negateWord,
        Int.natAbs_neg]) (Fin.cast hfin v) = v := fun _ => Fin.ext rfl
  let φ : Fin (d * (4 ^ greedyBound w * 4 ^ greedyBound w)) → Option (WordVar w) := fun v =>
    (immWordOptPos (negateWord w) (negateWord_isNonzero hw)
      (Fin.cast (by simp [greedyBound, greedyMaxEntry, negateWord, signedWeight_negateWord,
        Int.natAbs_neg]) v)).map (negWordVarEquiv w).symm
  have hcomp : (MvPolynomial.aeval (optVarEval (R := F) φ)).comp (MvPolynomial.rename (Fin.cast hfin)) =
      (MvPolynomial.rename (negWordVarEquiv w).symm).comp
        (MvPolynomial.aeval (optVarEval (immWordOptPos (negateWord w) (negateWord_isNonzero hw)))) := by
    refine MvPolynomial.algHom_ext fun v => ?_
    simp only [AlgHom.comp_apply, MvPolynomial.rename_X, MvPolynomial.aeval_X, optVarEval, φ, hcast_id]
    cases immWordOptPos (negateWord w) (negateWord_isNonzero hw) v <;> simp
  have happ := congrArg (fun (g : _ →ₐ[F] _) => g (immPoly F (4 ^ greedyBound (negateWord w)) d)) hcomp
  dsimp only [AlgHom.comp_apply] at happ
  rw [immPoly_cast_rename F hgb_eq] at happ
  unfold immWordPolyPerm immWordPolyPermPos immWordOpt
  rw [ite_eq_right hneg]
  exact happ

private theorem isSetMultilinearOn_finset_sum {R : Type} [CommSemiring R] {d : Nat} {ι : Type*}
    (w : WordSig d) (S : Finset (Fin d)) (T : Finset ι) (f : ι → MvPolynomial (WordVar w) R)
    (hf : ∀ i ∈ T, IsSetMultilinearOn w S (f i)) :
    IsSetMultilinearOn w S (∑ i ∈ T, f i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using isSetMultilinearOn_zero w S
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact isSetMultilinearOn_add (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- **Set-Multilinearity of `immWordPolyPerm` (`immWordPolyPerm_isSetMultilinearOn`):**
because `greedyAltPerm w` is a bijection on `Fin d`, every monomial appearing in
`immWordPolyPerm F w hw` picks exactly one variable from each block `i : Fin d`. -/
theorem immWordPolyPerm_isSetMultilinearOn (F : Type) [CommSemiring F] {d : Nat}
    (w : WordSig d) (hw : IsNonzeroWord w) :
    IsSetMultilinearOn w Finset.univ (immWordPolyPerm F w hw) := by
  classical
  have hpos_sm : ∀ (w' : WordSig d) (hw' : IsNonzeroWord w'),
      IsSetMultilinearOn w' Finset.univ (immWordPolyPermPos F w' hw') := by
    intro w' hw'
    unfold immWordPolyPermPos
    rw [immPoly_eq_sum_paths, map_sum]
    refine isSetMultilinearOn_finset_sum w' Finset.univ Finset.univ _ fun π _ => ?_
    by_cases hpath : IsIMMPath π
    · rw [ite_eq_left hpath]
      have haev : MvPolynomial.aeval (optVarEval (R := F) (immWordOptPos w' hw'))
          (MvPolynomial.monomial (pathExp π) (1 : F)) =
          ∏ t : Fin d, optVarEval (immWordOptPos w' hw') (immVar t (π t.castSucc) (π t.succ)) := by
        rw [← prod_genMat_eq_monomial F π, map_prod]
        refine Finset.prod_congr rfl fun t _ => by simp [genMat]
      rw [haev, immWordOptPos_path_eval]
      by_cases hcond : ∀ t : Fin d, immStepCond w' t (π t.castSucc).val (π t.succ).val
      · rw [ite_eq_left hcond]
        have hX : ∀ t : Fin d,
            (MvPolynomial.X (R := F)
              ⟨greedyAltPerm w' t, immStepIdx w' t (π t.castSucc).val (π t.succ).val⟩) =
              MvPolynomial.monomial (Finsupp.single
                (⟨greedyAltPerm w' t, immStepIdx w' t (π t.castSucc).val (π t.succ).val⟩ :
                  WordVar w') 1) 1 := fun _ => rfl
        simp_rw [hX]
        rw [← MvPolynomial.monomial_sum_one]
        intro μ hμ
        have hμ_eq : μ = ∑ t : Fin d, Finsupp.single
            (⟨greedyAltPerm w' t, immStepIdx w' t (π t.castSucc).val (π t.succ).val⟩ :
              WordVar w') 1 :=
          Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hμ)
        subst hμ_eq
        refine ⟨fun i _ => ?_, fun i hi => absurd (Finset.mem_univ i) hi⟩
        rw [Finset.sum_congr rfl (fun a _ => Finsupp.finsetSum_apply _ _ _), Finset.sum_comm]
        rw [Finset.sum_eq_single ((greedyAltPerm w').symm i)]
        · have hσ : greedyAltPerm w' ((greedyAltPerm w').symm i) = i :=
            (greedyAltPerm w').apply_symm_apply i
          let idxStep := immStepIdx w' ((greedyAltPerm w').symm i)
            (π ((greedyAltPerm w').symm i).castSucc).val (π ((greedyAltPerm w').symm i).succ).val
          rw [Finset.sum_eq_single (Fin.cast (by rw [hσ]) idxStep)]
          · have hvar : (⟨greedyAltPerm w' ((greedyAltPerm w').symm i), idxStep⟩ : WordVar w') =
                ⟨i, Fin.cast (by rw [hσ]) idxStep⟩ :=
              Sigma.ext hσ ((Fin.heq_ext_iff (congrArg (fun k => 4 ^ (w' k).natAbs) hσ)).mpr
                (by simp))
            change (Finsupp.single
                (⟨greedyAltPerm w' ((greedyAltPerm w').symm i), idxStep⟩ : WordVar w') 1)
                ⟨i, Fin.cast (by rw [hσ]) idxStep⟩ = 1
            rw [hvar, Finsupp.single_eq_same]
          · intro a _ hane
            rw [Finsupp.single_apply, ite_eq_right]
            intro h
            apply hane
            exact Fin.ext (by simpa [hσ] using congrArg (fun u : WordVar w' => u.2.val) h.symm)
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · intro t _ hne
          refine Finset.sum_eq_zero fun a _ => ?_
          have hfst : greedyAltPerm w' t ≠ i := fun h =>
            hne ((greedyAltPerm w').symm_apply_eq.mpr h.symm).symm
          rw [Finsupp.single_apply, ite_eq_right (fun h => hfst (congrArg Sigma.fst h))]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · rw [ite_eq_right hcond]; exact isSetMultilinearOn_zero _ _
    · rw [ite_eq_right hpath, map_zero]; exact isSetMultilinearOn_zero _ _
  by_cases hsum : 0 ≤ signedWeight w Finset.univ
  · unfold immWordPolyPerm immWordOpt
    rw [ite_eq_left hsum]
    exact hpos_sm w hw
  · rw [immWordPolyPerm_eq_rename_negate F hw hsum]
    refine isSetMultilinearOn_rename_equiv (negWordVarEquiv w).symm (fun v => ?_)
      (hpos_sm (negateWord w) (negateWord_isNonzero hw))
    rfl

/-- **`Lemma 7` Relative-Rank Lower Bound (`immWordPolyPerm_evalImbalancedRelRank_eq`):**
for **every** field `F` and **every** nonzero word signature `w : WordSig d` (positive or negative
signed weight), `evalImbalancedRelRank F w Finset.univ (immWordPolyPerm F w hw) =
  (1 / 2 : ℚ) ^ (signedWeight w Finset.univ).natAbs`. -/
theorem immWordPolyPerm_evalImbalancedRelRank_eq (F : Type) [Field F] {d : Nat}
    (w : WordSig d) (hw : IsNonzeroWord w) :
    evalImbalancedRelRank F w Finset.univ (immWordPolyPerm F w hw) =
      (1 / 2 : ℚ) ^ (signedWeight w Finset.univ).natAbs := by
  have hpos_rel : ∀ (w' : WordSig d) (hw' : IsNonzeroWord w')
      (hsum' : 0 ≤ signedWeight w' Finset.univ),
      evalImbalancedRelRank F w' Finset.univ (immWordPolyPermPos F w' hw') =
        (1 / 2 : ℚ) ^ (signedWeight w' Finset.univ).natAbs := by
    intro w' hw' hsum'
    refine le_antisymm (evalImbalancedRelRank_le_imbalance F hw' Finset.univ _) ?_
    have hsub := immWordPolyPermPos_matched_submatrix_eq_one F w' hw' hsum'
    have h1_rk : (1 : Matrix (NegMono w' Finset.univ) (NegMono w' Finset.univ) F).rank =
        Fintype.card (NegMono w' Finset.univ) :=
      Matrix.rank_one
    have hrk_ge : 2 ^ (2 * negWeight w' Finset.univ) ≤
        (imbalPDMatrix w' Finset.univ (immWordPolyPermPos F w' hw')).rank := by
      rw [← card_negMono w' Finset.univ, ← h1_rk, ← hsub]
      exact Matrix.rank_submatrix_le _ (matchedPosMonoPerm w' hw') id
    unfold evalImbalancedRelRank
    have htot := totalAbsWeight_eq_pos_add_neg hw' Finset.univ
    have hsgn := signedWeight_eq_pos_sub_neg hw' Finset.univ
    have hmn : 2 * negWeight w' Finset.univ + (signedWeight w' Finset.univ).natAbs =
        totalAbsWeight w' Finset.univ := by
      rw [htot, hsgn]; omega
    have hpos_den : (0 : ℚ) < (2 : ℚ) ^ totalAbsWeight w' Finset.univ := by positivity
    rw [le_div_iff₀ hpos_den]
    have h2pow : (1 / 2 : ℚ) ^ (signedWeight w' Finset.univ).natAbs *
        (2 : ℚ) ^ totalAbsWeight w' Finset.univ =
        (2 : ℚ) ^ (2 * negWeight w' Finset.univ) := by
      rw [← hmn, pow_add]
      have h1 : (1 / 2 : ℚ) ^ (signedWeight w' Finset.univ).natAbs *
          (2 : ℚ) ^ (signedWeight w' Finset.univ).natAbs = 1 := by
        rw [← mul_pow]; norm_num
      calc (1 / 2 : ℚ) ^ (signedWeight w' Finset.univ).natAbs *
            ((2 : ℚ) ^ (2 * negWeight w' Finset.univ) *
              (2 : ℚ) ^ (signedWeight w' Finset.univ).natAbs)
          = (2 : ℚ) ^ (2 * negWeight w' Finset.univ) *
              ((1 / 2 : ℚ) ^ (signedWeight w' Finset.univ).natAbs *
                (2 : ℚ) ^ (signedWeight w' Finset.univ).natAbs) := by ring
        _ = (2 : ℚ) ^ (2 * negWeight w' Finset.univ) := by rw [h1, mul_one]
    rw [h2pow]
    exact_mod_cast hrk_ge
  by_cases hsum : 0 ≤ signedWeight w Finset.univ
  · unfold immWordPolyPerm immWordOpt
    rw [ite_eq_left hsum]
    exact hpos_rel w hw hsum
  · rw [immWordPolyPerm_eq_rename_negate F hw hsum]
    have hneg_sum : 0 ≤ signedWeight (negateWord w) Finset.univ := by
      rw [signedWeight_negateWord]; omega
    have hrel_neg := hpos_rel (negateWord w) (negateWord_isNonzero hw) hneg_sum
    have hsym_eq : evalImbalancedRelRank F (negateWord w) Finset.univ
          (MvPolynomial.rename (negWordVarEquiv w)
            (MvPolynomial.rename (negWordVarEquiv w).symm
              (immWordPolyPermPos F (negateWord w) (negateWord_isNonzero hw)))) =
        evalImbalancedRelRank F w Finset.univ
          (MvPolynomial.rename (negWordVarEquiv w).symm
            (immWordPolyPermPos F (negateWord w) (negateWord_isNonzero hw))) :=
      evalImbalancedRelRank_rename_negateWord F w Finset.univ _
    have hcancel : MvPolynomial.rename (negWordVarEquiv w)
        (MvPolynomial.rename (negWordVarEquiv w).symm
          (immWordPolyPermPos F (negateWord w) (negateWord_isNonzero hw))) =
        immWordPolyPermPos F (negateWord w) (negateWord_isNonzero hw) := by
      rw [← AlgHom.comp_apply]
      have hid : (MvPolynomial.rename (negWordVarEquiv w)).comp
          (MvPolynomial.rename (negWordVarEquiv w).symm) =
          AlgHom.id F (MvPolynomial (WordVar (negateWord w)) F) := by
        exact MvPolynomial.algHom_ext fun v => by simp
      rw [hid, AlgHom.id_apply]
    rw [← hsym_eq, hcancel, hrel_neg, signedWeight_negateWord, Int.natAbs_neg]

private theorem setMultilinPart_eq_of_isSM {R : Type} [CommSemiring R] {d : Nat}
    {w : WordSig d} {S : Finset (Fin d)} {f : MvPolynomial (WordVar w) R}
    (hf : IsSetMultilinearOn w S f) :
    setMultilinPart w S f = f := by
  ext μ
  rw [coeff_setMultilinPart]
  by_cases hsm : isSMMono w S μ
  · rw [ite_eq_left hsm]
  · rw [ite_eq_right hsm]
    by_contra hne
    exact hsm (hf μ (MvPolynomial.mem_support_iff.mpr (Ne.symm hne)))

private theorem lemma7_pow_cancel {M bias s : Nat}
    (hub : (1 / 2 : ℚ) ^ s ≤ (M : ℚ) * (1 / 2 : ℚ) ^ (bias + s)) :
    2 ^ bias ≤ M := by
  have hpos_s : (0 : ℚ) < (1 / 2 : ℚ) ^ s := by positivity
  rw [pow_add, ← mul_assoc] at hub
  have h1 : (1 : ℚ) ≤ (M : ℚ) * (1 / 2 : ℚ) ^ bias :=
    le_of_mul_le_mul_right (by simpa only [one_mul] using hub) hpos_s
  have hpos_t : (0 : ℚ) < (2 : ℚ) ^ bias := by positivity
  have hpow_mul : (1 / 2 : ℚ) ^ bias * (2 : ℚ) ^ bias = 1 := by
    rw [← mul_pow]; norm_num
  have hq : (2 : ℚ) ^ bias ≤ (M : ℚ) := by
    calc (2 : ℚ) ^ bias = 1 * (2 : ℚ) ^ bias := (one_mul _).symm
      _ ≤ ((M : ℚ) * (1 / 2 : ℚ) ^ bias) * (2 : ℚ) ^ bias := mul_le_mul_of_nonneg_right h1 hpos_t.le
      _ = (M : ℚ) := by rw [mul_assoc, hpow_mul, mul_one]
  exact_mod_cast hq

/-- **`Lemma 7` (Set-Multilinear Circuit Lower Bound from `Treebias`,
`lst22_lemma7_imm_setMultilin_lb`):**
Over every field `F`, any well-formed `SetMultilinAlgCircuit F w` of product-depth `≤ Δ`
computing `c • immWordPolyPerm F w hw` (`c ≠ 0`) obeys
`2 ^ (Tstar.natPathBias w) ≤ d ^ (3 * d) * ((max 1 d) ^ Δ * C.size ^ (Δ + 1))`. -/
theorem lst22_lemma7_imm_setMultilin_lb (F : Type) [Field F] {d : Nat} (hd : 0 < d) (Δ : Nat)
    (w : WordSig d) (hw : IsNonzeroWord w)
    (C : SetMultilinAlgCircuit F w) (hWF : C.WellFormed)
    (hout : C.out < C.gates.length) (hws : C.wireSet C.out = Finset.univ)
    (hpd : C.wireProdDepth C.out ≤ Δ)
    {Tstar : WTree (Fin d)} (hVT : ValidCanonicalTreeOn hd Finset.univ Δ Tstar)
    (hTB : treeBias Δ (fun i => (w i : ℚ)) = Tstar.pathBias (fun i => (w i : ℚ)))
    {c : F} (hc : c ≠ 0) (heval : C.eval = c • immWordPolyPerm F w hw) :
    2 ^ (Tstar.natPathBias w) ≤ d ^ (3 * d) * ((max 1 d) ^ Δ * C.size ^ (Δ + 1)) := by
  have hub := lst22_theorem3_part1_circuit F hd Δ w C hWF hout hws hpd hVT hTB
  rw [heval, evalImbalancedRelRank_smul_eq F w Finset.univ hc,
    immWordPolyPerm_evalImbalancedRelRank_eq F w hw] at hub
  exact_mod_cast lemma7_pow_cancel hub

/-- **`Lemma 7` (Unrestricted Constant-Depth `IMM` Lower Bound via `Treebias`,
`lst22_lemma7_imm_constDepth_lb`):**
Over every field `F` with `HasInvertibleUpTo F d`, every well-formed unrestricted
`ConstDepthAlgCircuit F (d * (4 ^ greedyBound w * 4 ^ greedyBound w))` computing
`c • immPoly F (4 ^ greedyBound w) d` (`c ≠ 0`) obeys
`2 ^ (Tstar.natPathBias w) ≤
  d ^ (3 * d) * ((max 1 d) ^ (2 * C.prodDepth) * (lstConvOverhead d * C.wireSize) ^ (2 * C.prodDepth + 1))`,
with matrix dimension `4 ^ greedyBound w = max_i 4 ^ |w i|` whenever `|signedWeight w univ| ≤ 1`. -/
theorem lst22_lemma7_imm_constDepth_lb (F : Type) [Field F] {d : Nat} (hd : 0 < d)
    (hinv : HasInvertibleUpTo F d) (w : WordSig d) (hw : IsNonzeroWord w)
    (C : ConstDepthAlgCircuit F (d * (4 ^ greedyBound w * 4 ^ greedyBound w)))
    (hWF : C.WellFormed)
    {Tstar : WTree (Fin d)} (hVT : ValidCanonicalTreeOn hd Finset.univ (2 * C.prodDepth) Tstar)
    (hTB : treeBias (2 * C.prodDepth) (fun i => (w i : ℚ)) = Tstar.pathBias (fun i => (w i : ℚ)))
    {c : F} (hc : c ≠ 0) (heval : C.eval = c • immPoly F (4 ^ greedyBound w) d) :
    2 ^ (Tstar.natPathBias w) ≤
      d ^ (3 * d) *
        ((max 1 d) ^ (2 * C.prodDepth) * (lstConvOverhead d * C.wireSize) ^ (2 * C.prodDepth + 1)) := by
  have hub := lst22_theorem3_part1_constDepth F hd hinv w (immWordOpt w hw) C hWF hVT hTB
  have hproj : setMultilinPart w Finset.univ
        (MvPolynomial.aeval (optVarEval (immWordOpt w hw)) C.eval) =
      c • immWordPolyPerm F w hw := by
    rw [heval, map_smul, show MvPolynomial.aeval (optVarEval (immWordOpt w hw))
        (immPoly F (4 ^ greedyBound w) d) = immWordPolyPerm F w hw from rfl]
    exact setMultilinPart_eq_of_isSM
      (isSetMultilinearOn_smul c (immWordPolyPerm_isSetMultilinearOn F w hw))
  rw [hproj, evalImbalancedRelRank_smul_eq F w Finset.univ hc,
    immWordPolyPerm_evalImbalancedRelRank_eq F w hw] at hub
  exact_mod_cast lemma7_pow_cancel hub

end PNP.LST22DyadicTightnessAndIMMLem7Core
