/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BDS22RankMaxFormulaCore
import PNP.LSTConstantDepthConversionCore

/-!
# BDS '22 Relative-Rank Lower Bounds & Barrier Synthesis (`MFCS '22`)

This module completes the formalization of C. S. Bhargav, Sagnik Dutta, and Nitin Saxena
(*Improved Lower Bound, and Proof Barrier, for Constant Depth Algebraic Circuits*, *MFCS 2022*,
LIPIcs Vol. 241, Art. 18, `https://doi.org/10.4230/LIPIcs.MFCS.2022.18`), building on the
rank-maximal set-multilinear formula constructions of `PNP.BDS22RankMaxFormulaCore`:

1. **Imbalanced Rank Upper Bound `Lemma 7` & Greedy `IMM` Projection `Lemma 5` (`Section 1`):**
   - Proves `bds22_lemma7_relRank_ub` over `wpos = (bdsQ Δ λ - bdsP Δ λ) * mult`,
     `k = bdsQ Δ λ * mult` (`α = 1 - p/q`, case-splitting `2a ≤ D` vs `D < 2a` via
     `bds22_ineq3_mod_dist_ge`), and `bds22_lemma5_greedy_imm_proj` projecting `immPoly` onto an
     unbiased `{wpos, -k}` word of stack width `≤ 2k`.
2. **Main Theorems `Theorems 1–3` & `Corollary 4` (`Section 2`):**
   - Proves `bds22_theorem2_setMultilin_lb` (`F(Δ) - 1`), `bds22_theorem1_general_circuit_lb`
     (`F(2Δ) - 1` via `lst_depthDelta_to_setMultilinear`), `bds22_theorem3_multiSize_barrier`
     (relative-rank achievability at sizes `P_Δ, Q_Δ`), and `bds22_corollary4_relative_rank_barrier`.
-/

set_option autoImplicit false

namespace PNP.BDS22RelativeRankBarrierCore

open scoped BigOperators
open Matrix
open PNP.BDS22FibonacciDiophantineCore
open PNP.BDS22DirichletFractionalCostCore
open PNP.BDS22RankMaxFormulaCore
open PNP.LSTSetMultilinearImbalancedCore
open PNP.LSTConstantDepthConversionCore
open PNP.IteratedMatrixMultCore
open PNP.PartialDerivMatrixRankBounds

/-! ## Section 1: Relative-Rank Ceiling (`Lemma 7`) & Greedy `IMM` Projection (`Lemma 5`) -/

/-- Helper: if wire `j0 ∈ inputs` has `relrk ≤ B`, the disjoint product wire has `relrk ≤ B`. -/
private theorem list_prod_relRank_le_mem {F : Type} [Field F] {d : Nat} {w : WordSig d}
    (C : SetMultilinAlgCircuit F w) (hWF : C.WellFormed) (hw : IsNonzeroWord w)
    (inputs : List Nat) (hpw : inputs.Pairwise (fun a b => Disjoint (C.wireSet a) (C.wireSet b)))
    {j0 : Nat} (hj0 : j0 ∈ inputs) {B : ℚ} (hB : 0 ≤ B)
    (hbd : evalImbalancedRelRank F w (C.wireSet j0) (C.evalWire j0) ≤ B) :
    evalImbalancedRelRank F w (inputs.foldr (fun j acc => C.wireSet j ∪ acc) ∅)
      (inputs.map C.evalWire).prod ≤ B := by
  induction inputs with
  | nil => simp at hj0
  | cons a tl ih =>
      simp only [List.foldr_cons, List.map_cons, List.prod_cons]
      rcases List.pairwise_cons.mp hpw with ⟨hdisj_a, hpw_tl⟩
      have hmul := evalImbalancedRelRank_mul_le F (disjoint_foldr_proj C.wireSet (C.wireSet a) tl hdisj_a)
        (C.evalWire_isSetMultilinearOn hWF a)
        (isSetMultilinearOn_list_prod C tl (fun j _ => C.evalWire_isSetMultilinearOn hWF j) hpw_tl)
      rcases List.mem_cons.mp hj0 with rfl | hj0_tl
      · have htl1 := evalImbalancedRelRank_le_one F hw
          (tl.foldr (fun j acc => C.wireSet j ∪ acc) ∅) (tl.map C.evalWire).prod
        exact hmul.trans <| (mul_le_mul hbd htl1 (evalImbalancedRelRank_nonneg F w _ _) hB).trans_eq (mul_one B)
      · have ha1 := evalImbalancedRelRank_le_one F hw (C.wireSet a) (C.evalWire a)
        exact hmul.trans <|
          (mul_le_mul ha1 (ih hpw_tl hj0_tl) (evalImbalancedRelRank_nonneg F w _ _) zero_le_one).trans_eq
            (one_mul B)

/-- Helper: additive exponential relative-rank product bound across disjoint wires. -/
private theorem list_prod_relRank_le_sum {F : Type} [Field F] {d : Nat} {w : WordSig d}
    (C : SetMultilinAlgCircuit F w) (hWF : C.WellFormed) (hw : IsNonzeroWord w)
    (E : Nat → Nat) (inputs : List Nat)
    (hpw : inputs.Pairwise (fun a b => Disjoint (C.wireSet a) (C.wireSet b)))
    (hfac : ∀ j ∈ inputs, evalImbalancedRelRank F w (C.wireSet j) (C.evalWire j) ≤
      (1 / 2 : ℚ) ^ E j) :
    evalImbalancedRelRank F w (inputs.foldr (fun j acc => C.wireSet j ∪ acc) ∅)
      (inputs.map C.evalWire).prod ≤ (1 / 2 : ℚ) ^ (inputs.map E).sum := by
  induction inputs with
  | nil => simp; exact evalImbalancedRelRank_le_one F hw ∅ 1
  | cons a tl ih =>
      simp only [List.foldr_cons, List.map_cons, List.prod_cons, List.sum_cons, pow_add]
      rcases List.pairwise_cons.mp hpw with ⟨hdisj_a, hpw_tl⟩
      have hmul := evalImbalancedRelRank_mul_le F (disjoint_foldr_proj C.wireSet (C.wireSet a) tl hdisj_a)
        (C.evalWire_isSetMultilinearOn hWF a)
        (isSetMultilinearOn_list_prod C tl (fun j _ => C.evalWire_isSetMultilinearOn hWF j) hpw_tl)
      exact hmul.trans (mul_le_mul (hfac a (by simp)) (ih hpw_tl fun j hj => hfac j (by simp [hj]))
        (evalImbalancedRelRank_nonneg F w _ _) (by positivity))

/-- Helper: product-depth-`0` wire with `wpos ≤ |w idx|` obeys `relrk ≤ (1/2)^(wpos * |S_j|)`. -/
private theorem pd_zero_wire_relRank_le_wpos {F : Type} [Field F] {d wpos : Nat} {w : WordSig d}
    (hw : IsNonzeroWord w) (hw_ge : ∀ idx : Fin d, wpos ≤ (w idx).natAbs)
    (C : SetMultilinAlgCircuit F w) (hWF : C.WellFormed)
    {j : Nat} (hj : j < C.gates.length) (hpd0 : C.wireProdDepth j = 0)
    (hne : (C.wireSet j).Nonempty) :
    evalImbalancedRelRank F w (C.wireSet j) (C.evalWire j) ≤
      (1 / 2 : ℚ) ^ (wpos * (C.wireSet j).card) := by
  obtain ⟨coeffs, hsupp, heq⟩ := C.evalWire_in_nonSum_span hWF j hj
  by_cases hzero : ∀ g : Fin C.gates.length, coeffs g = 0
  · rw [show C.evalWire j = 0 by rw [heq]; exact Finset.sum_eq_zero fun g _ => by simp [hzero g],
      evalImbalancedRelRank_zero]
    positivity
  · push Not at hzero
    obtain ⟨g0, hg0⟩ := hzero
    have hs0 := hsupp g0 hg0
    have hpd_g0 := C.wireProdDepth_eq_gate hWF g0.isLt
    have hws_g0 : C.wireSet g0.val = (C.gates[g0.val]'g0.isLt).blockSet := by
      simp [SetMultilinAlgCircuit.wireSet, g0.isLt]
    cases hgate : C.gates[g0.val]'g0.isLt with
    | const _ => rw [← hs0.2.1, hws_g0, hgate] at hne; simp [SetMultilinGate.blockSet] at hne
    | smul _ _ _ => rw [hgate] at hs0; simp [SetMultilinGate.isSum] at hs0
    | sum _ _ => rw [hgate] at hs0; simp [SetMultilinGate.isSum] at hs0
    | prod _ _ => rw [hgate] at hpd_g0; simp only [setMultilinGateProdDepth] at hpd_g0; omega
    | var idx a =>
        rw [show C.wireSet j = {idx} by rw [← hs0.2.1, hws_g0, hgate]; rfl]
        simp only [Finset.card_singleton, mul_one]
        exact (evalImbalancedRelRank_le_imbalance F hw {idx} (C.evalWire j)).trans
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by simpa [signedWeight] using hw_ge idx))

/-- Helper: small-factor Diophantine lower bound for `Lemma 7` (`8 * |T| < λ ^ G(δ - 1)`). -/
private theorem lemma7_small_factor_bound {d Δ lam mult δ : Nat} (hΔ : 2 ≤ Δ) (hlam : 3 ≤ lam)
    (hmult : 1 ≤ mult) (hδ : 2 ≤ δ) (hδΔ : δ ≤ Δ) {w : WordSig d}
    (hw_vals : ∀ idx : Fin d,
      w idx = (((bdsQ Δ lam - bdsP Δ lam) * mult : Nat) : ℤ) ∨
      w idx = -(((bdsQ Δ lam * mult : Nat) : ℤ)))
    (T : Finset (Fin d)) (hsmall : 8 * T.card < lam ^ bdsG (δ - 1)) :
    bdsQ Δ lam * mult * T.card ≤
      16 * lam ^ (bdsG δ - 1) * (signedWeight w T).natAbs := by
  set p := bdsP Δ lam; set q := bdsQ Δ lam; set wpos := (q - p) * mult; set k := q * mult
  have hp_pos : 1 ≤ p := bdsP_pos (by omega)
  have h2p_le_q : 2 * p ≤ q := two_mul_bdsP_le_bdsQ (by omega)
  have hq_le_2lp : q ≤ 2 * lam * p := bdsQ_le_two_lam_bdsP hΔ (by omega)
  have hq_pos : 1 ≤ q := by have := bdsQ_pos (Δ := Δ) (by omega : 1 ≤ lam); omega
  have hwpos_pos : 1 ≤ wpos := Nat.mul_pos (by omega) hmult
  have hk_pos : 1 ≤ k := Nat.mul_pos hq_pos hmult
  have hw_nz : IsNonzeroWord w := fun idx => (hw_vals idx).elim (by omega) (by omega)
  set P := posIndices w T; set N := negIndices w T
  have hcard : P.card + N.card = T.card := by
    rw [← Finset.card_union_of_disjoint (disjoint_posIndices_negIndices _ T),
      posIndices_union_negIndices hw_nz T]
  have hsgn_T : signedWeight w T = (P.card : ℤ) * (wpos : ℤ) - (N.card : ℤ) * (k : ℤ) := by
    unfold signedWeight
    rw [← posIndices_union_negIndices hw_nz T, Finset.sum_union (disjoint_posIndices_negIndices _ T)]
    have hP : ∑ idx ∈ P, w idx = (P.card : ℤ) * (wpos : ℤ) := by
      have hc : ∀ idx ∈ P, w idx = (wpos : ℤ) := fun idx hidx => by
        have hpos := (Finset.mem_filter.mp hidx).2
        rcases hw_vals idx with h | h
        · exact h
        · rw [h] at hpos; exfalso; omega
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
    have hN : ∑ idx ∈ N, w idx = -((N.card : ℤ) * (k : ℤ)) := by
      have hc : ∀ idx ∈ N, w idx = -(k : ℤ) := fun idx hidx => by
        have hneg := (Finset.mem_filter.mp hidx).2
        rcases hw_vals idx with h | h
        · rw [h] at hneg; exfalso; omega
        · exact h
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]; ring
    rw [hP, hN]; ring
  have hG2 : 2 ≤ bdsG δ := by
    have := bdsG_mono hδ; simp only [bdsG_two] at this; exact this
  by_cases hPN : P.card ≤ N.card
  · have hneg_abs : (signedWeight w T).natAbs = ((N.card - P.card) * q + P.card * p) * mult := by
      have hsub : signedWeight w T =
          -((((((N.card - P.card) * q + P.card * p) * mult : Nat) : ℤ))) := by
        rw [hsgn_T]
        have hpq : (wpos : ℤ) = ((q : ℤ) - (p : ℤ)) * (mult : ℤ) := by
          dsimp only [wpos]; rw [Nat.cast_mul, Nat.cast_sub (by omega)]
        have hnp : ((N.card - P.card : Nat) : ℤ) = (N.card : ℤ) - (P.card : ℤ) := Nat.cast_sub hPN
        push_cast [k]; rw [hpq, hnp]; ring
      rw [hsub, Int.natAbs_neg, Int.natAbs_natCast]
    have hDp : T.card * p ≤ 2 * ((N.card - P.card) * q + P.card * p) := by
      have h1 : (N.card - P.card) * p ≤ (N.card - P.card) * q := Nat.mul_le_mul_left _ (by omega)
      have h2 : T.card = 2 * P.card + (N.card - P.card) := by omega
      rw [h2, Nat.add_mul]; nlinarith
    have hklam : k * T.card ≤ 4 * lam * (signedWeight w T).natAbs := by
      calc k * T.card ≤ (2 * lam * p) * mult * T.card :=
            Nat.mul_le_mul_right T.card (Nat.mul_le_mul_right mult hq_le_2lp)
        _ = 2 * lam * mult * (T.card * p) := by ring
        _ ≤ 2 * lam * mult * (2 * ((N.card - P.card) * q + P.card * p)) := Nat.mul_le_mul_left _ hDp
        _ = 4 * lam * (signedWeight w T).natAbs := by rw [hneg_abs]; ring
    have hpow1 : lam ≤ lam ^ (bdsG δ - 1) := by
      nth_rw 1 [← pow_one lam]; exact Nat.pow_le_pow_right (by omega) (by omega)
    calc k * T.card ≤ 4 * lam * (signedWeight w T).natAbs := hklam
      _ ≤ 16 * lam * (signedWeight w T).natAbs := by nlinarith
      _ ≤ 16 * lam ^ (bdsG δ - 1) * (signedWeight w T).natAbs :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 hpow1)
  · have hNP : N.card < P.card := Nat.lt_of_not_ge hPN
    have hT2P : T.card ≤ 2 * P.card := by omega
    have hP_lt : 8 * P.card < lam ^ bdsG (δ - 1) := by
      have : P.card ≤ T.card := Finset.card_le_card (Finset.filter_subset _ _)
      omega
    have hineq3 := bds22_ineq3_mod_dist_ge hΔ hlam hδ hδΔ hP_lt
    set qm := (P.card * p) % q; set dm := (P.card * p) / q
    have hq_pos : (0 : ℚ) < (q : ℚ) := by
      exact_mod_cast (by have := bdsQ_pos (Δ := Δ) (by omega : 1 ≤ lam); omega : 0 < q)
    have hqm_lt : qm < q := Nat.mod_lt _ (by have := bdsQ_pos (Δ := Δ) (by omega : 1 ≤ lam); omega)
    have hlam_pos : (0 : ℚ) < 8 * (lam : ℚ) ^ (bdsG δ - 1) := by positivity
    have hx_le1 : (P.card : ℚ) / (8 * (lam : ℚ) ^ (bdsG δ - 1)) * (q : ℚ) ≤ (qm : ℚ) :=
      (le_div_iff₀ hq_pos).mp (hineq3.trans (min_le_left _ _))
    have hx_le2 : (P.card : ℚ) / (8 * (lam : ℚ) ^ (bdsG δ - 1)) * (q : ℚ) ≤ ((q - qm : Nat) : ℚ) := by
      have hr : (1 - (qm : ℚ) / (q : ℚ)) * (q : ℚ) = ((q - qm : Nat) : ℚ) := by
        rw [Nat.cast_sub (Nat.le_of_lt hqm_lt)]; field_simp [hq_pos.ne']
      exact (mul_le_mul_of_nonneg_right (hineq3.trans (min_le_right _ _)) hq_pos.le).trans_eq hr
    have hx_min : (P.card : ℚ) / (8 * (lam : ℚ) ^ (bdsG δ - 1)) * (q : ℚ) ≤
        ((min qm (q - qm) : Nat) : ℚ) := by
      by_cases hmn : qm ≤ q - qm
      · rw [min_eq_left hmn]; exact hx_le1
      · rw [min_eq_right (Nat.le_of_not_ge hmn)]; exact hx_le2
    have hmul_nat : q * P.card ≤ 8 * lam ^ (bdsG δ - 1) * min qm (q - qm) := by
      have hdiv : (P.card : ℚ) * (q : ℚ) / (8 * (lam : ℚ) ^ (bdsG δ - 1)) ≤
          ((min qm (q - qm) : Nat) : ℚ) := by
        simpa [div_mul_eq_mul_div] using hx_min
      have hq1 : (q : ℚ) * (P.card : ℚ) ≤
          8 * (lam : ℚ) ^ (bdsG δ - 1) * ((min qm (q - qm) : Nat) : ℚ) := by
        linarith [(div_le_iff₀ hlam_pos).mp hdiv]
      exact_mod_cast hq1
    have hdiv_mod : (P.card : ℤ) * (p : ℤ) = (dm : ℤ) * (q : ℤ) + (qm : ℤ) := by
      have hnat : P.card * p = dm * q + qm := by
        simpa [dm, qm, Nat.mul_comm] using (Nat.div_add_mod (P.card * p) q).symm
      exact_mod_cast hnat
    have hsgn_fac : signedWeight w T =
        (((P.card : ℤ) - (N.card : ℤ) - (dm : ℤ)) * (q : ℤ) - (qm : ℤ)) * (mult : ℤ) := by
      rw [hsgn_T]
      have hpq : (wpos : ℤ) = ((q : ℤ) - (p : ℤ)) * (mult : ℤ) := by
        dsimp only [wpos]; rw [Nat.cast_mul, Nat.cast_sub (by omega)]
      push_cast [k]; rw [hpq]
      calc (P.card : ℤ) * (((q : ℤ) - (p : ℤ)) * (mult : ℤ)) - (N.card : ℤ) * ((q : ℤ) * (mult : ℤ))
          = ((P.card : ℤ) * (q : ℤ) - (N.card : ℤ) * (q : ℤ) - (P.card : ℤ) * (p : ℤ)) * (mult : ℤ) := by
            ring
        _ = (((P.card : ℤ) - (N.card : ℤ) - (dm : ℤ)) * (q : ℤ) - (qm : ℤ)) * (mult : ℤ) := by
            rw [hdiv_mod]; ring
    have hmin_le_abs : min qm (q - qm) * mult ≤ (signedWeight w T).natAbs := by
      rw [hsgn_fac, Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul_right mult
        (int_mul_sub_nat_abs_ge_mod_min ((P.card : ℤ) - (N.card : ℤ) - (dm : ℤ)) hqm_lt)
    calc k * T.card ≤ (q * mult) * (2 * P.card) := Nat.mul_le_mul_left _ hT2P
      _ = 2 * mult * (q * P.card) := by ring
      _ ≤ 2 * mult * (8 * lam ^ (bdsG δ - 1) * min qm (q - qm)) := Nat.mul_le_mul_left _ hmul_nat
      _ = 16 * lam ^ (bdsG δ - 1) * (min qm (q - qm) * mult) := by ring
      _ ≤ 16 * lam ^ (bdsG δ - 1) * (signedWeight w T).natAbs := Nat.mul_le_mul_left _ hmin_le_abs

/-- **BDS '22 Relative-Rank Ceiling (`bds22_lemma7_relRank_ub`, Lemma 7):**
Over every field `F`, for `Δ ≥ 2`, `λ ≥ 3`, `mult ≥ 1`, let `p = bdsP Δ λ`, `q = bdsQ Δ λ`,
`wpos = (q - p) * mult`, `k = q * mult`, and let `w : WordSig d` take values in `{wpos, -k}`.
Every well-formed `SetMultilinAlgCircuit F w` `C` satisfies, for all `1 ≤ δ ≤ Δ` and wires
`i < C.gates.length` with `C.wireProdDepth i ≤ δ` and `λ ^ G(δ) ≤ 8 * |C.wireSet i|`,
`evalImbalancedRelRank F w (C.wireSet i) (C.evalWire i) ≤ C.size ^ δ * (1 / 2) ^ ((k * λ) / 128)`. -/
theorem bds22_lemma7_relRank_ub (F : Type) [Field F] {d Δ lam mult : Nat}
    (hΔ : 2 ≤ Δ) (hlam : 3 ≤ lam) (hmult : 1 ≤ mult)
    {w : WordSig d}
    (hw_vals : ∀ idx : Fin d,
      w idx = (((bdsQ Δ lam - bdsP Δ lam) * mult : Nat) : ℤ) ∨
      w idx = -(((bdsQ Δ lam * mult : Nat) : ℤ)))
    (C : SetMultilinAlgCircuit F w) (hWF : C.WellFormed) :
    ∀ δ : Nat, 1 ≤ δ → δ ≤ Δ →
      ∀ i (_hi : i < C.gates.length),
        C.wireProdDepth i ≤ δ → lam ^ bdsG δ ≤ 8 * (C.wireSet i).card →
        evalImbalancedRelRank F w (C.wireSet i) (C.evalWire i) ≤
          (C.size : ℚ) ^ δ * (1 / 2 : ℚ) ^ ((bdsQ Δ lam * mult * lam) / 128) := by
  set p := bdsP Δ lam; set q := bdsQ Δ lam; set wpos := (q - p) * mult; set k := q * mult
  have hp_pos : 1 ≤ p := bdsP_pos (by omega)
  have h2p_le_q : 2 * p ≤ q := two_mul_bdsP_le_bdsQ (by omega)
  have hwpos_pos : 1 ≤ wpos := Nat.mul_pos (by omega) hmult
  have hk_pos : 1 ≤ k := Nat.mul_pos (by omega : 1 ≤ q) hmult
  have hwpos_le_k : wpos ≤ k := Nat.mul_le_mul_right mult (Nat.sub_le q p)
  have hk_le_2wpos : k ≤ 2 * wpos := by
    have : q ≤ 2 * (q - p) := by omega
    calc k = q * mult := rfl
      _ ≤ (2 * (q - p)) * mult := Nat.mul_le_mul_right mult this
      _ = 2 * wpos := by dsimp only [wpos]; ring
  have hw_nz : IsNonzeroWord w := fun idx => (hw_vals idx).elim (by omega) (by omega)
  have hw_ge : ∀ idx : Fin d, wpos ≤ (w idx).natAbs := fun idx => by
    rcases hw_vals idx with h | h <;> rw [h]
    · simp only [Int.natAbs_natCast, le_refl]
    · simp only [Int.natAbs_neg, Int.natAbs_natCast]; exact hwpos_le_k
  intro δ hδ1 hδΔ
  induction δ with
  | zero => omega
  | succ δ' ih =>
      intro i hi hpd hlarge
      refine (C.evalWire_relRank_le_of_nonSum hWF hi
          (B := (C.size : ℚ) ^ δ' * (1 / 2 : ℚ) ^ ((k * lam) / 128)) (by positivity)
          fun g hg_ns hg_ws hg_pd => ?_).trans
        (le_of_eq (by rw [pow_succ' (C.size : ℚ) δ']; ring))
      rw [← hg_ws] at hlarge ⊢
      have hg_pd' : C.wireProdDepth g.val ≤ δ' + 1 := hg_pd.trans hpd
      have hge := C.evalWire_eq_gate hWF g.isLt
      have hgw := hWF.1 g.val g.isLt
      have hpd_g := C.wireProdDepth_eq_gate hWF g.isLt
      have hws_g : C.wireSet g.val = (C.gates[g.val]'g.isLt).blockSet := by
        simp [SetMultilinAlgCircuit.wireSet, g.isLt]
      have hsz1 : (1 : ℚ) ≤ (C.size : ℚ) := by
        have h1 : 1 ≤ C.size := by unfold SetMultilinAlgCircuit.size; omega
        exact_mod_cast h1
      have hsz_pow : (1 : ℚ) ≤ (C.size : ℚ) ^ δ' := one_le_pow₀ hsz1
      cases hg : C.gates[g.val]'g.isLt with
      | const _ =>
          rw [hws_g, hg] at hlarge
          simp only [SetMultilinGate.blockSet, Finset.card_empty, mul_zero] at hlarge
          have : 1 ≤ lam ^ bdsG (δ' + 1) := Nat.one_le_pow _ _ (by omega)
          omega
      | smul _ _ _ => rw [hg] at hg_ns; simp [SetMultilinGate.isSum] at hg_ns
      | sum _ _ => rw [hg] at hg_ns; simp [SetMultilinGate.isSum] at hg_ns
      | var idx _ =>
          rw [hws_g, hg] at hlarge ⊢
          simp only [SetMultilinGate.blockSet, Finset.card_singleton, mul_one] at hlarge ⊢
          cases δ' with
          | zero =>
              simp only [Nat.zero_add, bdsG_one, pow_one] at hlarge
              have hsgn : (k * lam) / 128 ≤ (signedWeight w {idx}).natAbs := by
                have h1 : k * lam ≤ 16 * wpos := by nlinarith
                have h3 : wpos ≤ (signedWeight w {idx}).natAbs := by
                  simpa [signedWeight] using hw_ge idx
                omega
              calc evalImbalancedRelRank F w {idx} (C.evalWire g.val)
                  ≤ (1 / 2 : ℚ) ^ (signedWeight w {idx}).natAbs :=
                    evalImbalancedRelRank_le_imbalance F hw_nz {idx} (C.evalWire g.val)
                _ ≤ (1 / 2 : ℚ) ^ ((k * lam) / 128) :=
                    pow_le_pow_of_le_one (by norm_num) (by norm_num) hsgn
                _ = (C.size : ℚ) ^ 0 * (1 / 2 : ℚ) ^ ((k * lam) / 128) := by simp
          | succ m =>
              exfalso
              have hG2 : 2 ≤ bdsG (m + 2) := by
                have := bdsG_mono (show 2 ≤ m + 2 by omega); simp only [bdsG_two] at this; exact this
              have h8 : lam ^ 2 ≤ 8 := (Nat.pow_le_pow_right (by omega) hG2).trans hlarge
              nlinarith
      | prod S inputs =>
          rw [hg] at hge hgw hpd_g
          have hS_eq : C.wireSet g.val = S := by rw [hws_g, hg]; rfl
          have hS_fold := hgw.2.2; have hpw := hgw.2.1
          rw [hS_eq, hge, ← hS_fold]; simp only [evalSetMultilinGate]
          rw [hS_eq, ← hS_fold] at hlarge
          cases δ' with
          | zero =>
              have hfac : ∀ j ∈ inputs,
                  evalImbalancedRelRank F w (C.wireSet j) (C.evalWire j) ≤
                    (1 / 2 : ℚ) ^ (wpos * (C.wireSet j).card) := fun j hj => by
                have hpd0 : C.wireProdDepth j = 0 := by
                  have hle : C.wireProdDepth j + 1 ≤ C.wireProdDepth g.val := by
                    rw [hpd_g]; exact Nat.add_le_add_right
                      (le_listMax (List.mem_map.mpr ⟨j, hj, rfl⟩)) 1
                  omega
                exact pd_zero_wire_relRank_le_wpos hw_nz hw_ge C hWF
                  (Nat.lt_trans (hgw.1 j hj).1 g.isLt) hpd0 (hgw.1 j hj).2
              have hprod := list_prod_relRank_le_sum C hWF hw_nz
                (fun j => wpos * (C.wireSet j).card) inputs hpw hfac
              have hsum_eq : (inputs.map fun j => wpos * (C.wireSet j).card).sum =
                  wpos * (inputs.foldr (fun j acc => C.wireSet j ∪ acc) ∅).card := by
                rw [card_foldr_union_eq_sum_map C.wireSet inputs hpw,
                  list_map_mul_sum wpos (fun j => (C.wireSet j).card) inputs]
              rw [hsum_eq] at hprod
              simp only [Nat.zero_add, bdsG_one, pow_one] at hlarge
              have hexp : (k * lam) / 128 ≤
                  wpos * (inputs.foldr (fun j acc => C.wireSet j ∪ acc) ∅).card := by
                have h1 : k * lam ≤ 16 * (wpos * (inputs.foldr (fun j acc => C.wireSet j ∪ acc) ∅).card) := by
                  calc k * lam ≤ (2 * wpos) * (8 * (inputs.foldr (fun j acc => C.wireSet j ∪ acc) ∅).card) :=
                        Nat.mul_le_mul hk_le_2wpos hlarge
                    _ = 16 * (wpos * (inputs.foldr (fun j acc => C.wireSet j ∪ acc) ∅).card) := by ring
                omega
              calc evalImbalancedRelRank F w _ _
                  ≤ (1 / 2 : ℚ) ^ (wpos * (inputs.foldr (fun j acc => C.wireSet j ∪ acc) ∅).card) := hprod
                _ ≤ (1 / 2 : ℚ) ^ ((k * lam) / 128) :=
                    pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp
                _ = (C.size : ℚ) ^ 0 * (1 / 2 : ℚ) ^ ((k * lam) / 128) := by simp
          | succ m =>
              by_cases hhas : ∃ j0 ∈ inputs, lam ^ bdsG (m + 1) ≤ 8 * (C.wireSet j0).card
              · obtain ⟨j0, hj0, hj0_large⟩ := hhas
                have hj0_pd : C.wireProdDepth j0 ≤ m + 1 := by
                  have hle : C.wireProdDepth j0 + 1 ≤ C.wireProdDepth g.val := by
                    rw [hpd_g]; exact Nat.add_le_add_right
                      (le_listMax (List.mem_map.mpr ⟨j0, hj0, rfl⟩)) 1
                  omega
                exact list_prod_relRank_le_mem C hWF hw_nz inputs hpw hj0 (by positivity)
                  (ih (by omega) (by omega) j0 (Nat.lt_trans (hgw.1 j0 hj0).1 g.isLt) hj0_pd hj0_large)
              · push Not at hhas
                have hfac_nat := fun j hj =>
                  lemma7_small_factor_bound hΔ hlam hmult (show 2 ≤ m + 2 by omega) hδΔ hw_vals
                    (C.wireSet j) (hhas j hj)
                have hsum_nat := sum_map_le_mul_sum_map (fun j => k * (C.wireSet j).card)
                  (fun j => (signedWeight w (C.wireSet j)).natAbs)
                  (16 * lam ^ (bdsG (m + 2) - 1)) inputs hfac_nat
                have hmap_k : (inputs.map fun j => k * (C.wireSet j).card).sum =
                    k * (inputs.foldr (fun j acc => C.wireSet j ∪ acc) ∅).card := by
                  rw [card_foldr_union_eq_sum_map C.wireSet inputs hpw,
                    list_map_mul_sum k (fun j => (C.wireSet j).card) inputs]
                rw [hmap_k] at hsum_nat
                set E := (inputs.map fun j => (signedWeight w (C.wireSet j)).natAbs).sum
                have hG2 : 2 ≤ bdsG (m + 2) := by
                  have := bdsG_mono (show 2 ≤ m + 2 by omega); simp only [bdsG_two] at this; exact this
                have hlam_pow : lam ^ bdsG (m + 2) = lam ^ (bdsG (m + 2) - 1) * lam := by
                  conv_lhs => rw [show bdsG (m + 2) = (bdsG (m + 2) - 1) + 1 by omega, pow_succ]
                have hcancel : lam ^ (bdsG (m + 2) - 1) * (k * lam) ≤
                    lam ^ (bdsG (m + 2) - 1) * (128 * E) := by
                  calc lam ^ (bdsG (m + 2) - 1) * (k * lam)
                      = k * lam ^ bdsG (m + 2) := by rw [hlam_pow]; ring
                    _ ≤ k * (8 * (inputs.foldr (fun j acc => C.wireSet j ∪ acc) ∅).card) :=
                        Nat.mul_le_mul_left k hlarge
                    _ ≤ 8 * (16 * lam ^ (bdsG (m + 2) - 1) * E) := by nlinarith
                    _ = lam ^ (bdsG (m + 2) - 1) * (128 * E) := by ring
                have hexp : (k * lam) / 128 ≤ E := by
                  have := Nat.le_of_mul_le_mul_left hcancel (by positivity)
                  omega
                have hprod := list_prod_relRank_le_sum C hWF hw_nz
                  (fun j => (signedWeight w (C.wireSet j)).natAbs) inputs hpw
                  (fun j _ => evalImbalancedRelRank_le_imbalance F hw_nz _ _)
                calc evalImbalancedRelRank F w _ _
                    ≤ (1 / 2 : ℚ) ^ E := hprod
                  _ ≤ (1 / 2 : ℚ) ^ ((k * lam) / 128) :=
                      pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp
                  _ = 1 * (1 / 2 : ℚ) ^ ((k * lam) / 128) := (one_mul _).symm
                  _ ≤ (C.size : ℚ) ^ (m + 1) * (1 / 2 : ℚ) ^ ((k * lam) / 128) :=
                      mul_le_mul_of_nonneg_right hsz_pow (by positivity)

/-- Greedy two-weight imbalanced word assigning `+wpos` while `greedyPrefixSum < k` and `-k`
otherwise. -/
def greedyTwoWeightWord (wpos k d : Nat) : WordSig d := fun i =>
  if greedyPrefixSum wpos k i.val < k then (wpos : ℤ) else -(k : ℤ)

/-- Every entry of `greedyTwoWeightWord` lies in `{wpos, -k}`. -/
theorem greedyTwoWeightWord_vals {wpos k d : Nat} (i : Fin d) :
    greedyTwoWeightWord wpos k d i = (wpos : ℤ) ∨
      greedyTwoWeightWord wpos k d i = -(k : ℤ) := by
  unfold greedyTwoWeightWord; split_ifs with h <;> [exact Or.inl rfl; exact Or.inr rfl]

/-- `greedyTwoWeightWord` is nonzero whenever `1 ≤ wpos` and `1 ≤ k`. -/
theorem greedyTwoWeightWord_isNonzero {wpos k d : Nat} (hwpos : 1 ≤ wpos) (hk : 1 ≤ k) :
    IsNonzeroWord (greedyTwoWeightWord wpos k d) := fun i =>
  (greedyTwoWeightWord_vals (wpos := wpos) (k := k) (d := d) i).elim (by omega) (by omega)

/-- Signed weight over `Finset.univ` equals `greedyPrefixSum wpos k d`. -/
theorem greedyPrefixSum_eq_signedWeight {wpos k d : Nat} :
    (greedyPrefixSum wpos k d : ℤ) = signedWeight (greedyTwoWeightWord wpos k d) Finset.univ := by
  induction d with
  | zero => simp [greedyPrefixSum, signedWeight]
  | succ d ih =>
      unfold signedWeight
      rw [Fin.sum_univ_castSucc, show (∑ i : Fin d, greedyTwoWeightWord wpos k (d + 1) i.castSucc) =
        signedWeight (greedyTwoWeightWord wpos k d) Finset.univ from rfl, ← ih]
      simp only [greedyPrefixSum, greedyTwoWeightWord, Fin.val_last]
      split_ifs with hlt
      · push_cast; ring
      · rw [Nat.cast_sub (Nat.le_of_not_gt hlt)]; ring

/-- Helper: positive/negative membership in `greedyTwoWeightWord` from prefix sum test. -/
private theorem greedy_mem_pos {wpos k d : Nat} (hwpos : 1 ≤ wpos) (p : Fin d)
    (hlt : greedyPrefixSum wpos k p.val < k) :
    p ∈ posIndices (greedyTwoWeightWord wpos k d) Finset.univ := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  simp only [greedyTwoWeightWord, hlt, ↓reduceIte]; omega

private theorem greedy_mem_neg {wpos k d : Nat} (hk : 1 ≤ k) (p : Fin d)
    (hlt : ¬ greedyPrefixSum wpos k p.val < k) :
    p ∈ negIndices (greedyTwoWeightWord wpos k d) Finset.univ := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  simp only [greedyTwoWeightWord, hlt, ↓reduceIte]; omega

private def greedyPosVar (wpos k d : Nat) (p : Fin d)
    (hlt : greedyPrefixSum wpos k p.val < k) (x : Nat) :
    WordVar (greedyTwoWeightWord wpos k d) :=
  ⟨p, ⟨x % 4 ^ wpos, by
    have hw : (greedyTwoWeightWord wpos k d p).natAbs = wpos := by simp [greedyTwoWeightWord, hlt]
    rw [hw]; exact Nat.mod_lt _ (by positivity)⟩⟩

private def greedyNegVar (wpos k d : Nat) (p : Fin d)
    (hlt : ¬ greedyPrefixSum wpos k p.val < k) (x : Nat) :
    WordVar (greedyTwoWeightWord wpos k d) :=
  ⟨p, ⟨x % 4 ^ k, by
    have hw : (greedyTwoWeightWord wpos k d p).natAbs = k := by simp [greedyTwoWeightWord, hlt]
    rw [hw]; exact Nat.mod_lt _ (by positivity)⟩⟩

/-- Stack-transition option projection from `IMM_{n, d}` (`4 ^ (2 * k) ≤ n`) onto
`WordVar (greedyTwoWeightWord wpos k d)` (`[BDS22-E6]`). -/
def greedyImmToWordVarOpt (wpos k d n : Nat) :
    Fin (d * (n * n)) → Option (WordVar (greedyTwoWeightWord wpos k d)) := fun v =>
  let p : Fin d := (finProdFinEquiv.symm v).1
  let ij := finProdFinEquiv.symm (finProdFinEquiv.symm v).2
  let i : Nat := ij.1.val; let j : Nat := ij.2.val
  if hlt : greedyPrefixSum wpos k p.val < k then
    if i < 4 ^ greedyPrefixSum wpos k p.val ∧ j < 4 ^ (2 * k) ∧ j / 4 ^ wpos = i then
      some (greedyPosVar wpos k d p hlt j)
    else none
  else
    if j < 4 ^ (greedyPrefixSum wpos k p.val - k) ∧ i < 4 ^ (2 * k) ∧ i / 4 ^ k = j then
      some (greedyNegVar wpos k d p hlt i)
    else none

/-- **Greedy `IMM` Word Polynomial (`greedyImmWordPoly`):** image of
`immPoly F (4 ^ (2 * k)) d` under `optVarEval (greedyImmToWordVarOpt wpos k d (4 ^ (2 * k)))`. -/
noncomputable def greedyImmWordPoly (F : Type) [CommSemiring F] (wpos k d : Nat) :
    MvPolynomial (WordVar (greedyTwoWeightWord wpos k d)) F :=
  have : NeZero (4 ^ (2 * k)) := ⟨by positivity⟩
  MvPolynomial.aeval (optVarEval (greedyImmToWordVarOpt wpos k d (4 ^ (2 * k))))
    (immPoly F (4 ^ (2 * k)) d)

private theorem greedyOptVarEval_immVar (F : Type) [CommSemiring F]
    (wpos k d n : Nat) (p : Fin d) (i j : Fin n) :
    optVarEval (R := F) (greedyImmToWordVarOpt wpos k d n) (immVar p i j) =
      if hlt : greedyPrefixSum wpos k p.val < k then
        if i.val < 4 ^ greedyPrefixSum wpos k p.val ∧ j.val < 4 ^ (2 * k) ∧
            j.val / 4 ^ wpos = i.val then MvPolynomial.X (greedyPosVar wpos k d p hlt j.val)
        else 0
      else
        if j.val < 4 ^ (greedyPrefixSum wpos k p.val - k) ∧ i.val < 4 ^ (2 * k) ∧
            i.val / 4 ^ k = j.val then MvPolynomial.X (greedyNegVar wpos k d p hlt i.val)
        else 0 := by
  unfold optVarEval greedyImmToWordVarOpt immVar
  simp only [Equiv.symm_apply_apply]; split_ifs <;> simp

private theorem greedyOptVarEval_eq_zero_or_X (F : Type) [CommSemiring F]
    (wpos k d n : Nat) (p : Fin d) (i j : Fin n) :
    optVarEval (R := F) (greedyImmToWordVarOpt wpos k d n) (immVar p i j) = 0 ∨
      ∃ a : Fin (4 ^ (greedyTwoWeightWord wpos k d p).natAbs),
        optVarEval (R := F) (greedyImmToWordVarOpt wpos k d n) (immVar p i j) =
          MvPolynomial.X ⟨p, a⟩ := by
  rw [greedyOptVarEval_immVar]
  split_ifs with hlt h1 h2
  · exact Or.inr ⟨(greedyPosVar wpos k d p hlt j.val).2, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨(greedyNegVar wpos k d p hlt i.val).2, rfl⟩
  · exact Or.inl rfl

/-- Evaluating `greedyImmToWordVarOpt` on `immPoly F n d` for any `4 ^ (2 * k) ≤ n` agrees
identically with `greedyImmWordPoly F wpos k d` (`[BDS22-E6]`). -/
theorem optVarEval_greedyImmToWordVarOpt_immPoly (F : Type) [CommSemiring F]
    {wpos k d n : Nat} (hwpos : 1 ≤ wpos) (hwk : wpos ≤ k) (hn : 4 ^ (2 * k) ≤ n) :
    have : NeZero n := ⟨by have h1 : 1 ≤ 4 ^ (2 * k) := Nat.one_le_pow _ _ (by omega); omega⟩
    MvPolynomial.aeval (optVarEval (greedyImmToWordVarOpt wpos k d n)) (immPoly F n d) =
      greedyImmWordPoly F wpos k d := by
  classical
  have hn_pos : n ≠ 0 := by have h1 : 1 ≤ 4 ^ (2 * k) := Nat.one_le_pow _ _ (by omega); omega
  have : NeZero n := ⟨hn_pos⟩
  have : NeZero (4 ^ (2 * k)) := ⟨by positivity⟩
  change MvPolynomial.aeval (optVarEval (greedyImmToWordVarOpt wpos k d n)) (immPoly F n d) =
    MvPolynomial.aeval (optVarEval (greedyImmToWordVarOpt wpos k d (4 ^ (2 * k))))
      (immPoly F (4 ^ (2 * k)) d)
  rw [immPoly_eq_sum_paths, immPoly_eq_sum_paths, map_sum, map_sum]
  let emb : (Fin (d + 1) → Fin (4 ^ (2 * k))) → (Fin (d + 1) → Fin n) := fun p r =>
    Fin.castLE hn (p r)
  have hemb_inj : Function.Injective emb := fun p1 p2 h =>
    funext fun r => Fin.ext (by
      have hval := congrArg (fun x : Fin n => x.val) (congrFun h r)
      simpa [emb] using hval)
  have hemb_term : ∀ p : Fin (d + 1) → Fin (4 ^ (2 * k)),
      MvPolynomial.aeval (optVarEval (R := F) (greedyImmToWordVarOpt wpos k d n))
        (if IsIMMPath (emb p) then MvPolynomial.monomial (pathExp (emb p)) (1 : F) else 0) =
      MvPolynomial.aeval (optVarEval (R := F) (greedyImmToWordVarOpt wpos k d (4 ^ (2 * k))))
        (if IsIMMPath p then MvPolynomial.monomial (pathExp p) (1 : F) else 0) := fun p => by
    have hp_iff : IsIMMPath (emb p) ↔ IsIMMPath p := by
      simp only [IsIMMPath, emb, Fin.ext_iff, Fin.val_castLE, Fin.val_zero]
    by_cases hp : IsIMMPath p
    · have hp' := hp_iff.mpr hp
      rw [ite_eq_left hp', ite_eq_left hp, ← prod_genMat_eq_monomial F (emb p),
        ← prod_genMat_eq_monomial F p, map_prod, map_prod]
      refine Finset.prod_congr rfl fun idx _ => ?_
      simp [genMat, MvPolynomial.aeval_X, greedyOptVarEval_immVar, emb]
    · simp [hp, mt hp_iff.mp hp]
  have houtside : ∀ π : Fin (d + 1) → Fin n, π ∉ Finset.univ.image emb →
      MvPolynomial.aeval (optVarEval (R := F) (greedyImmToWordVarOpt wpos k d n))
        (if IsIMMPath π then MvPolynomial.monomial (pathExp π) (1 : F) else 0) = 0 := fun π hnot => by
    by_cases hp : IsIMMPath π
    · rw [ite_eq_left hp, ← prod_genMat_eq_monomial F π, map_prod]
      have hbad : ∃ p : Fin d, ¬ ((π p.castSucc).val < 4 ^ (2 * k) ∧
          (π p.succ).val < 4 ^ (2 * k)) := by
        by_contra hall; push Not at hall; apply hnot
        have hlt_all : ∀ r : Fin (d + 1), (π r).val < 4 ^ (2 * k) := fun r => by
          cases r using Fin.cases with
          | zero => rw [hp.1]; simp
          | succ q => exact (hall q).2
        exact Finset.mem_image.mpr ⟨fun r => ⟨(π r).val, hlt_all r⟩, Finset.mem_univ _, funext fun _ => rfl⟩
      obtain ⟨p, hpbad⟩ := hbad
      refine Finset.prod_eq_zero (Finset.mem_univ p) ?_
      simp only [genMat, MvPolynomial.aeval_X, greedyOptVarEval_immVar]
      have hlt_s := greedyPrefixSum_lt hwpos hwk p.val
      split_ifs with hlt h1 h2
      · exact absurd ⟨h1.1.trans (Nat.pow_lt_pow_right (by omega) hlt_s), h1.2.1⟩ hpbad
      · rfl
      · exact absurd ⟨h2.2.1, h2.1.trans (Nat.pow_lt_pow_right (by omega) (by omega))⟩ hpbad
      · rfl
    · simp [hp]
  rw [← Finset.sum_subset (Finset.subset_univ _) (fun π _ h => houtside π h),
    Finset.sum_image (fun _ _ _ _ h => hemb_inj h)]
  exact Finset.sum_congr rfl fun π _ => hemb_term π

private def greedyBackwardState (wpos k d : Nat) (hwpos : 1 ≤ wpos) (hk : 1 ≤ k)
    (q : NegMono (greedyTwoWeightWord wpos k d) Finset.univ) : ∀ t ≤ d, Nat
  | t, ht =>
      if h : t = d then 0
      else
        let next := greedyBackwardState wpos k d hwpos hk q (t + 1) (by omega)
        if hlt : greedyPrefixSum wpos k t < k then next / 4 ^ wpos
        else next * 4 ^ k + (q ⟨⟨t, by omega⟩, greedy_mem_neg hk ⟨t, by omega⟩ hlt⟩).val
  termination_by t => d - t

private theorem greedyBackwardState_lt (wpos k d : Nat) (hwpos : 1 ≤ wpos) (hwk : wpos ≤ k)
    (q : NegMono (greedyTwoWeightWord wpos k d) Finset.univ) :
    ∀ t (ht : t ≤ d), greedyBackwardState wpos k d hwpos (hwpos.trans hwk) q t ht <
      4 ^ greedyPrefixSum wpos k t := by
  intro t ht
  induction hrem : d - t generalizing t with
  | zero => rw [greedyBackwardState, dite_eq_left (by omega : t = d)]; positivity
  | succ m ih =>
      rw [greedyBackwardState, dite_eq_right (by omega : t ≠ d)]
      have hnext := ih (t + 1) (by omega) (by omega)
      split_ifs with hlt
      · have hstep : greedyPrefixSum wpos k (t + 1) = greedyPrefixSum wpos k t + wpos := by
          simp [greedyPrefixSum, hlt]
        rw [hstep, pow_add] at hnext
        exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr hnext
      · have hge : k ≤ greedyPrefixSum wpos k t := Nat.le_of_not_gt hlt
        have hstep : greedyPrefixSum wpos k (t + 1) = greedyPrefixSum wpos k t - k := by
          simp [greedyPrefixSum, hlt]
        rw [hstep] at hnext
        let qidx : ↥(negIndices (greedyTwoWeightWord wpos k d) Finset.univ) :=
          ⟨⟨t, by omega⟩, greedy_mem_neg (hwpos.trans hwk) ⟨t, by omega⟩ hlt⟩
        have hw : (greedyTwoWeightWord wpos k d ⟨t, by omega⟩).natAbs = k := by
          simp [greedyTwoWeightWord, hlt]
        have hqlt : (q qidx).val < 4 ^ k := lt_of_lt_of_eq (q qidx).isLt (congrArg (4 ^ ·) hw)
        have hpow : 4 ^ greedyPrefixSum wpos k t = 4 ^ (greedyPrefixSum wpos k t - k) * 4 ^ k := by
          rw [← pow_add, Nat.sub_add_cancel hge]
        rw [hpow]
        have hmul : (greedyBackwardState wpos k d hwpos (hwpos.trans hwk) q (t + 1) (by omega) + 1) *
            4 ^ k ≤ 4 ^ (greedyPrefixSum wpos k t - k) * 4 ^ k := Nat.mul_le_mul_right _ hnext
        linarith

private def greedyMatchedPosMono (wpos k d : Nat) (hwpos : 1 ≤ wpos) (hk : 1 ≤ k)
    (q : NegMono (greedyTwoWeightWord wpos k d) Finset.univ) :
    PosMono (greedyTwoWeightWord wpos k d) Finset.univ := fun idx =>
  have hlt : greedyPrefixSum wpos k idx.1.val < k := by
    have hgt := (Finset.mem_filter.mp idx.2).2
    unfold greedyTwoWeightWord at hgt; split_ifs at hgt with h <;> [exact h; omega]
  ⟨greedyBackwardState wpos k d hwpos hk q (idx.1.val + 1) idx.1.isLt % 4 ^ wpos, by
    have hw : (greedyTwoWeightWord wpos k d idx.1).natAbs = wpos := by simp [greedyTwoWeightWord, hlt]
    rw [hw]; exact Nat.mod_lt _ (by positivity)⟩

private theorem greedyImmToWordVar_path_eval (F : Type) [CommSemiring F]
    (wpos k d : Nat) (π : Fin (d + 1) → Fin (4 ^ (2 * k))) :
    (∏ p : Fin d, optVarEval (R := F) (greedyImmToWordVarOpt wpos k d (4 ^ (2 * k)))
        (immVar p (π p.castSucc) (π p.succ))) =
      if ∀ p : Fin d,
          if greedyPrefixSum wpos k p.val < k then
            (π p.castSucc).val < 4 ^ greedyPrefixSum wpos k p.val ∧
            (π p.succ).val / 4 ^ wpos = (π p.castSucc).val
          else
            (π p.succ).val < 4 ^ (greedyPrefixSum wpos k p.val - k) ∧
            (π p.castSucc).val / 4 ^ k = (π p.succ).val
      then
        ∏ p : Fin d,
          if hlt : greedyPrefixSum wpos k p.val < k then
            MvPolynomial.X (greedyPosVar wpos k d p hlt (π p.succ).val)
          else MvPolynomial.X (greedyNegVar wpos k d p hlt (π p.castSucc).val)
      else 0 := by
  classical
  by_cases hvalid : ∀ p : Fin d,
      if greedyPrefixSum wpos k p.val < k then
        (π p.castSucc).val < 4 ^ greedyPrefixSum wpos k p.val ∧
        (π p.succ).val / 4 ^ wpos = (π p.castSucc).val
      else
        (π p.succ).val < 4 ^ (greedyPrefixSum wpos k p.val - k) ∧
        (π p.castSucc).val / 4 ^ k = (π p.succ).val
  · rw [ite_eq_left hvalid]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [greedyOptVarEval_immVar]
    have hp := hvalid p
    by_cases hlt : greedyPrefixSum wpos k p.val < k
    · rw [ite_eq_left hlt] at hp
      rw [dite_eq_left hlt, dite_eq_left hlt, ite_eq_left ⟨hp.1, (π p.succ).isLt, hp.2⟩]
    · rw [ite_eq_right hlt] at hp
      rw [dite_eq_right hlt, dite_eq_right hlt, ite_eq_left ⟨hp.1, (π p.castSucc).isLt, hp.2⟩]
  · rw [ite_eq_right hvalid]
    push Not at hvalid; obtain ⟨p, hp⟩ := hvalid
    refine Finset.prod_eq_zero (Finset.mem_univ p) ?_
    rw [greedyOptVarEval_immVar]
    by_cases hlt : greedyPrefixSum wpos k p.val < k
    · rw [ite_eq_left hlt] at hp; rw [dite_eq_left hlt, ite_eq_right]; exact fun hc => hp ⟨hc.1, hc.2.2⟩
    · rw [ite_eq_right hlt] at hp; rw [dite_eq_right hlt, ite_eq_right]; exact fun hc => hp ⟨hc.1, hc.2.2⟩

/-- Helper predicate matching a path `π` with `(matchedPosMono q₁, q₂)`. -/
private def greedyPathCond {wpos k d : Nat} (hwpos : 1 ≤ wpos) (hk : 1 ≤ k)
    (q₁ q₂ : NegMono (greedyTwoWeightWord wpos k d) Finset.univ)
    (π : Fin (d + 1) → Fin (4 ^ (2 * k))) : Prop :=
  (π 0).val = 0 ∧ (π (Fin.last d)).val = 0 ∧
  ∀ p : Fin d,
    if hlt : greedyPrefixSum wpos k p.val < k then
      (π p.castSucc).val < 4 ^ greedyPrefixSum wpos k p.val ∧
      (π p.succ).val / 4 ^ wpos = (π p.castSucc).val ∧
      (π p.succ).val % 4 ^ wpos =
        (greedyMatchedPosMono wpos k d hwpos hk q₁ ⟨p, greedy_mem_pos hwpos p hlt⟩).val
    else
      (π p.succ).val < 4 ^ (greedyPrefixSum wpos k p.val - k) ∧
      (π p.castSucc).val / 4 ^ k = (π p.succ).val ∧
      (π p.castSucc).val % 4 ^ k = (q₂ ⟨p, greedy_mem_neg hk p hlt⟩).val

/-- **Submatrix Identity for `greedyImmWordPoly`:** the `NegMono × NegMono` submatrix on rows
`greedyMatchedPosMono` equals `1` over every commutative semiring `F`. -/
theorem greedyImmWordPoly_matched_submatrix_eq_one (F : Type) [CommSemiring F]
    {wpos k d : Nat} (hwpos : 1 ≤ wpos) (hwk : wpos ≤ k) :
    (imbalPDMatrix (greedyTwoWeightWord wpos k d) Finset.univ
        (greedyImmWordPoly F wpos k d)).submatrix
      (greedyMatchedPosMono wpos k d hwpos (hwpos.trans hwk)) id =
      (1 : Matrix (NegMono (greedyTwoWeightWord wpos k d) Finset.univ)
        (NegMono (greedyTwoWeightWord wpos k d) Finset.univ) F) := by
  classical
  have hk1 : 1 ≤ k := hwpos.trans hwk
  have : NeZero (4 ^ (2 * k)) := ⟨by positivity⟩
  ext q₁ q₂
  simp only [Matrix.submatrix_apply, id_eq, imbalPDMatrix, Matrix.of_apply, Matrix.one_apply]
  have hdef : greedyImmWordPoly F wpos k d =
      MvPolynomial.aeval (optVarEval (greedyImmToWordVarOpt wpos k d (4 ^ (2 * k))))
        (immPoly F (4 ^ (2 * k)) d) := rfl
  rw [hdef, immPoly_eq_sum_paths, map_sum, MvPolynomial.coeff_sum]
  let layerVar : (Fin (d + 1) → Fin (4 ^ (2 * k))) → Fin d →
      WordVar (greedyTwoWeightWord wpos k d) := fun π p =>
    if hlt : greedyPrefixSum wpos k p.val < k then greedyPosVar wpos k d p hlt (π p.succ).val
    else greedyNegVar wpos k d p hlt (π p.castSucc).val
  let targetVar : Fin d → WordVar (greedyTwoWeightWord wpos k d) := fun p =>
    if hlt : greedyPrefixSum wpos k p.val < k then
      ⟨p, greedyMatchedPosMono wpos k d hwpos hk1 q₁ ⟨p, greedy_mem_pos hwpos p hlt⟩⟩
    else ⟨p, q₂ ⟨p, greedy_mem_neg hk1 p hlt⟩⟩
  have hterm : ∀ π : Fin (d + 1) → Fin (4 ^ (2 * k)),
      (MvPolynomial.aeval (optVarEval (greedyImmToWordVarOpt wpos k d (4 ^ (2 * k))))
        (if IsIMMPath π then MvPolynomial.monomial (pathExp π) (1 : F) else 0)).coeff
          (combineWordMono (greedyTwoWeightWord wpos k d) Finset.univ
            (greedyMatchedPosMono wpos k d hwpos hk1 q₁) q₂) =
      if greedyPathCond hwpos hk1 q₁ q₂ π then (1 : F) else 0 := fun π => by
    by_cases hpath : IsIMMPath π
    · rw [ite_eq_left hpath]
      have haev : MvPolynomial.aeval (optVarEval (greedyImmToWordVarOpt wpos k d (4 ^ (2 * k))))
          (MvPolynomial.monomial (pathExp π) (1 : F)) =
          ∏ p : Fin d, optVarEval (R := F) (greedyImmToWordVarOpt wpos k d (4 ^ (2 * k)))
            (immVar p (π p.castSucc) (π p.succ)) := by
        rw [← prod_genMat_eq_monomial F π, map_prod]
        refine Finset.prod_congr rfl fun p _ => by simp [genMat]
      rw [haev, greedyImmToWordVar_path_eval F wpos k d π]
      have hprod_eq :
          (∏ p : Fin d, if hlt : greedyPrefixSum wpos k p.val < k then
              (MvPolynomial.X (R := F) (greedyPosVar wpos k d p hlt (π p.succ).val))
            else (MvPolynomial.X (R := F) (greedyNegVar wpos k d p hlt (π p.castSucc).val))) =
          MvPolynomial.monomial (∑ p : Fin d, Finsupp.single (layerVar π p) 1) (1 : F) := by
        have hX : ∀ p : Fin d,
            (if hlt : greedyPrefixSum wpos k p.val < k then
              (MvPolynomial.X (R := F) (greedyPosVar wpos k d p hlt (π p.succ).val))
            else (MvPolynomial.X (R := F) (greedyNegVar wpos k d p hlt (π p.castSucc).val))) =
            MvPolynomial.monomial (Finsupp.single (layerVar π p) 1) (1 : F) := fun p => by
          dsimp only [layerVar]; split_ifs <;> rfl
        simp_rw [hX, ← MvPolynomial.monomial_sum_one]
      have hcomb_eq : combineWordMono (greedyTwoWeightWord wpos k d) Finset.univ
          (greedyMatchedPosMono wpos k d hwpos hk1 q₁) q₂ =
          ∑ p : Fin d, Finsupp.single (targetVar p) 1 := by
        ext v; rw [Finsupp.finsetSum_apply]
        simp only [combineWordMono, Finsupp.add_apply, posMonoExp_apply, negMonoExp_apply]
        rw [Finset.sum_eq_single v.1]
        · by_cases hlt : greedyPrefixSum wpos k v.1.val < k
          · have hp := greedy_mem_pos (d := d) hwpos v.1 hlt
            have hn := Finset.disjoint_left.mp (disjoint_posIndices_negIndices _ _) hp
            simp only [hp, hn, ↓reduceDIte, add_zero, targetVar, hlt, Finsupp.single_apply]
            rcases v with ⟨i, a⟩
            by_cases hEq : greedyMatchedPosMono wpos k d hwpos hk1 q₁ ⟨i, hp⟩ = a
            · simp [hEq]
            · have hne : (⟨i, greedyMatchedPosMono wpos k d hwpos hk1 q₁ ⟨i, hp⟩⟩ :
                  WordVar (greedyTwoWeightWord wpos k d)) ≠ ⟨i, a⟩ :=
                fun h => hEq (eq_of_heq (Sigma.mk.inj h).2)
              simp [hne, hEq]
          · have hn := greedy_mem_neg (d := d) hk1 v.1 hlt
            have hp := Finset.disjoint_right.mp (disjoint_posIndices_negIndices _ _) hn
            simp only [hp, hn, ↓reduceDIte, zero_add, targetVar, hlt, Finsupp.single_apply]
            rcases v with ⟨i, a⟩
            by_cases hEq : q₂ ⟨i, hn⟩ = a
            · simp [hEq]
            · have hne : (⟨i, q₂ ⟨i, hn⟩⟩ : WordVar (greedyTwoWeightWord wpos k d)) ≠ ⟨i, a⟩ :=
                fun h => hEq (eq_of_heq (Sigma.mk.inj h).2)
              simp [hne, hEq]
        · intro p _ hpne
          have htf : (targetVar p).1 = p := by dsimp only [targetVar]; split_ifs <;> rfl
          rw [Finsupp.single_apply, ite_eq_right (fun h => hpne (htf ▸ congrArg Sigma.fst h))]
        · intro hnot; exact absurd (Finset.mem_univ v.1) hnot
      split_ifs with hval hcond
      · have hlv_eq : ∀ p : Fin d, layerVar π p = targetVar p := fun p => by
          have hp := hcond.2.2 p
          by_cases hlt : greedyPrefixSum wpos k p.val < k
          · rw [dite_eq_left hlt] at hp
            dsimp only [layerVar, targetVar]; rw [dite_eq_left hlt, dite_eq_left hlt]
            exact Sigma.ext rfl (heq_of_eq (Fin.ext hp.2.2))
          · rw [dite_eq_right hlt] at hp
            dsimp only [layerVar, targetVar]; rw [dite_eq_right hlt, dite_eq_right hlt]
            exact Sigma.ext rfl (heq_of_eq (Fin.ext hp.2.2))
        rw [hprod_eq, hcomb_eq, MvPolynomial.coeff_monomial,
          Finset.sum_congr rfl (fun p _ => by rw [hlv_eq p]), ite_eq_left rfl]
      · rw [hprod_eq, MvPolynomial.coeff_monomial, ite_eq_right]
        intro heq_exp; apply hcond
        refine ⟨by rw [hpath.1]; rfl, by rw [hpath.2]; rfl, fun p => ?_⟩
        have hp := hval p
        have hlf : (layerVar π p).1 = p := by dsimp only [layerVar]; split_ifs <;> rfl
        have hpt := congrArg (fun m : WordVar (greedyTwoWeightWord wpos k d) →₀ Nat =>
          m (layerVar π p)) heq_exp
        have hlhs : (∑ p' : Fin d, Finsupp.single (layerVar π p') 1) (layerVar π p) = 1 := by
          rw [Finsupp.finsetSum_apply, Finset.sum_eq_single p]
          · simp
          · intro p' _ hp'; rw [Finsupp.single_apply, ite_eq_right fun h =>
              hp' (by have h' := congrArg Sigma.fst h; dsimp only [layerVar] at h'; split_ifs at h' <;> exact h')]
          · intro hnot; exact absurd (Finset.mem_univ p) hnot
        rw [hlhs, hcomb_eq, Finsupp.finsetSum_apply, Finset.sum_eq_single p] at hpt
        · by_cases hlt : greedyPrefixSum wpos k p.val < k
          · rw [ite_eq_left hlt] at hp; rw [dite_eq_left hlt]
            have heqv : layerVar π p = targetVar p := by
              by_contra hneq; rw [Finsupp.single_apply, ite_eq_right (Ne.symm hneq)] at hpt; omega
            dsimp only [layerVar, targetVar] at heqv; rw [dite_eq_left hlt, dite_eq_left hlt] at heqv
            exact ⟨hp.1, hp.2, congrArg (fun v : WordVar _ => v.2.val) heqv⟩
          · rw [ite_eq_right hlt] at hp; rw [dite_eq_right hlt]
            have heqv : layerVar π p = targetVar p := by
              by_contra hneq; rw [Finsupp.single_apply, ite_eq_right (Ne.symm hneq)] at hpt; omega
            dsimp only [layerVar, targetVar] at heqv; rw [dite_eq_right hlt, dite_eq_right hlt] at heqv
            exact ⟨hp.1, hp.2, congrArg (fun v : WordVar _ => v.2.val) heqv⟩
        · intro p' _ hp'
          have htf : (targetVar p').1 = p' := by dsimp only [targetVar]; split_ifs <;> rfl
          rw [Finsupp.single_apply, ite_eq_right fun h => hp' (by have := congrArg Sigma.fst h; rwa [htf, hlf] at this)]
        · intro hnot; exact absurd (Finset.mem_univ p) hnot
      · exfalso; apply hval; intro p
        rename_i hc'; have hp := hc'.2.2 p
        by_cases hlt : greedyPrefixSum wpos k p.val < k
        · rw [dite_eq_left hlt] at hp; rw [ite_eq_left hlt]; exact ⟨hp.1, hp.2.1⟩
        · rw [dite_eq_right hlt] at hp; rw [ite_eq_right hlt]; exact ⟨hp.1, hp.2.1⟩
      · simp
    · simp only [hpath, ↓reduceIte, map_zero, AddMonoidAlgebra.coeff_zero]
      split_ifs with hc
      · exfalso; exact hpath ⟨Fin.ext hc.1, Fin.ext hc.2.1⟩
      · rfl
  simp_rw [hterm]
  have hunique : ∀ π : Fin (d + 1) → Fin (4 ^ (2 * k)), greedyPathCond hwpos hk1 q₁ q₂ π →
      q₁ = q₂ ∧ ∀ t : Fin (d + 1),
        (π t).val = greedyBackwardState wpos k d hwpos hk1 q₁ t.val (Nat.le_of_lt_succ t.isLt) := by
    intro π ⟨h0, _, hstep⟩
    have hbw0 : greedyBackwardState wpos k d hwpos hk1 q₁ 0 (Nat.zero_le d) = 0 := by
      have h := greedyBackwardState_lt wpos k d hwpos hwk q₁ 0 (Nat.zero_le d)
      simp only [greedyPrefixSum, pow_zero] at h; omega
    have hfwd : ∀ t (ht : t ≤ d),
        (π ⟨t, Nat.lt_succ_of_le ht⟩).val = greedyBackwardState wpos k d hwpos hk1 q₁ t ht := by
      intro t
      induction t with
      | zero => intro _; rw [hbw0]; exact h0
      | succ t ih =>
          intro ht
          have ht0 : t < d := ht
          have hprev := ih (Nat.le_of_succ_le ht)
          have hp := hstep ⟨t, ht0⟩
          have hbw_step : greedyBackwardState wpos k d hwpos hk1 q₁ t (Nat.le_of_succ_le ht) =
              if hlt : greedyPrefixSum wpos k t < k then
                greedyBackwardState wpos k d hwpos hk1 q₁ (t + 1) ht / 4 ^ wpos
              else greedyBackwardState wpos k d hwpos hk1 q₁ (t + 1) ht * 4 ^ k +
                (q₁ ⟨⟨t, ht0⟩, greedy_mem_neg hk1 ⟨t, ht0⟩ hlt⟩).val := by
            rw [greedyBackwardState, dite_eq_right (by omega : t ≠ d)]
          by_cases hlt : greedyPrefixSum wpos k t < k
          · rw [dite_eq_left hlt] at hp hbw_step
            have h1 := Nat.div_add_mod (π ⟨t + 1, Nat.lt_succ_of_le ht⟩).val (4 ^ wpos)
            have h2 := Nat.div_add_mod (greedyBackwardState wpos k d hwpos hk1 q₁ (t + 1) ht) (4 ^ wpos)
            have hdiv : (π ⟨t + 1, Nat.lt_succ_of_le ht⟩).val / 4 ^ wpos =
                greedyBackwardState wpos k d hwpos hk1 q₁ (t + 1) ht / 4 ^ wpos := by
              have hcs : ((⟨t, ht0⟩ : Fin d).castSucc) =
                  ⟨t, Nat.lt_succ_of_le (Nat.le_of_succ_le ht)⟩ := Fin.ext rfl
              change (π (⟨t, ht0⟩ : Fin d).succ).val / 4 ^ wpos = _
              rw [hp.2.1, hcs, hprev, hbw_step]
            have hmod : (π ⟨t + 1, Nat.lt_succ_of_le ht⟩).val % 4 ^ wpos =
                greedyBackwardState wpos k d hwpos hk1 q₁ (t + 1) ht % 4 ^ wpos := hp.2.2
            rw [hdiv, hmod] at h1; omega
          · rw [dite_eq_right hlt] at hp hbw_step
            let qidx : ↥(negIndices (greedyTwoWeightWord wpos k d) Finset.univ) :=
              ⟨⟨t, ht0⟩, greedy_mem_neg hk1 ⟨t, ht0⟩ hlt⟩
            have hw : (greedyTwoWeightWord wpos k d ⟨t, ht0⟩).natAbs = k := by
              simp [greedyTwoWeightWord, hlt]
            have hq1_lt : (q₁ qidx).val < 4 ^ k := lt_of_lt_of_eq (q₁ qidx).isLt (congrArg (4 ^ ·) hw)
            have hdiv_bw : greedyBackwardState wpos k d hwpos hk1 q₁ t (Nat.le_of_succ_le ht) / 4 ^ k =
                greedyBackwardState wpos k d hwpos hk1 q₁ (t + 1) ht := by
              rw [hbw_step, Nat.mul_comm _ (4 ^ k), Nat.mul_add_div (by positivity),
                Nat.div_eq_of_lt hq1_lt, add_zero]
            have hdiv_pi : (π ⟨t, Nat.lt_succ_of_le (Nat.le_of_succ_le ht)⟩).val / 4 ^ k =
                (π ⟨t + 1, Nat.lt_succ_of_le ht⟩).val := hp.2.1
            rw [← hdiv_pi, hprev, hdiv_bw]
    refine ⟨?_, fun t => hfwd t.val (Nat.le_of_lt_succ t.isLt)⟩
    ext idx
    have ht0 : idx.1.val < d := idx.1.isLt
    have hnotlt : ¬ greedyPrefixSum wpos k idx.1.val < k := by
      have hneg := (Finset.mem_filter.mp idx.2).2
      unfold greedyTwoWeightWord at hneg; split_ifs at hneg with h <;> [omega; exact h]
    have hp := hstep idx.1; rw [dite_eq_right hnotlt] at hp
    have hprev := hfwd idx.1.val (Nat.le_of_lt ht0)
    have hbw_step : greedyBackwardState wpos k d hwpos hk1 q₁ idx.1.val (Nat.le_of_lt ht0) =
        greedyBackwardState wpos k d hwpos hk1 q₁ (idx.1.val + 1) ht0 * 4 ^ k + (q₁ idx).val := by
      rw [greedyBackwardState, dite_eq_right (by omega : idx.1.val ≠ d), dite_eq_right hnotlt]
    have hw : (greedyTwoWeightWord wpos k d idx.1).natAbs = k := by
      simp [greedyTwoWeightWord, hnotlt]
    have hq1_lt : (q₁ idx).val < 4 ^ k := lt_of_lt_of_eq (q₁ idx).isLt (congrArg (4 ^ ·) hw)
    have hmod_bw : greedyBackwardState wpos k d hwpos hk1 q₁ idx.1.val (Nat.le_of_lt ht0) % 4 ^ k =
        (q₁ idx).val := by
      rw [hbw_step, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hq1_lt]
    rw [← hmod_bw, ← hprev]; exact hp.2.2
  by_cases hq : q₁ = q₂
  · subst hq
    let π₀ : Fin (d + 1) → Fin (4 ^ (2 * k)) := fun t =>
      ⟨greedyBackwardState wpos k d hwpos hk1 q₁ t.val (Nat.le_of_lt_succ t.isLt),
        lt_of_lt_of_le (greedyBackwardState_lt wpos k d hwpos hwk q₁ t.val (Nat.le_of_lt_succ t.isLt))
          (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_lt (greedyPrefixSum_lt hwpos hwk t.val)))⟩
    have hπ₀_cond : greedyPathCond hwpos hk1 q₁ q₁ π₀ := by
      refine ⟨?_, ?_, fun p => ?_⟩
      · have h := greedyBackwardState_lt wpos k d hwpos hwk q₁ 0 (Nat.zero_le d)
        simp only [greedyPrefixSum, pow_zero] at h
        change greedyBackwardState wpos k d hwpos hk1 q₁ 0 (Nat.zero_le d) = 0; omega
      · change greedyBackwardState wpos k d hwpos hk1 q₁ d (le_refl d) = 0
        rw [greedyBackwardState, dite_eq_left rfl]
      · by_cases hlt : greedyPrefixSum wpos k p.val < k
        · rw [dite_eq_left hlt]
          have hbw : greedyBackwardState wpos k d hwpos hk1 q₁ p.val (Nat.le_of_lt p.isLt) =
              greedyBackwardState wpos k d hwpos hk1 q₁ (p.val + 1) p.isLt / 4 ^ wpos := by
            rw [greedyBackwardState, dite_eq_right (by omega : p.val ≠ d), dite_eq_left hlt]
          exact ⟨greedyBackwardState_lt wpos k d hwpos hwk q₁ p.val (Nat.le_of_lt p.isLt), hbw.symm, rfl⟩
        · rw [dite_eq_right hlt]
          let qidx : ↥(negIndices (greedyTwoWeightWord wpos k d) Finset.univ) :=
            ⟨p, greedy_mem_neg hk1 p hlt⟩
          have hbw : greedyBackwardState wpos k d hwpos hk1 q₁ p.val (Nat.le_of_lt p.isLt) =
              greedyBackwardState wpos k d hwpos hk1 q₁ (p.val + 1) p.isLt * 4 ^ k + (q₁ qidx).val := by
            rw [greedyBackwardState, dite_eq_right (by omega : p.val ≠ d), dite_eq_right hlt]
          have hstep : greedyPrefixSum wpos k (p.val + 1) = greedyPrefixSum wpos k p.val - k := by
            simp [greedyPrefixSum, hlt]
          have hnext_lt : greedyBackwardState wpos k d hwpos hk1 q₁ (p.val + 1) p.isLt <
              4 ^ (greedyPrefixSum wpos k p.val - k) := by
            rw [← hstep]; exact greedyBackwardState_lt wpos k d hwpos hwk q₁ (p.val + 1) p.isLt
          have hw : (greedyTwoWeightWord wpos k d p).natAbs = k := by simp [greedyTwoWeightWord, hlt]
          have hq1_lt : (q₁ qidx).val < 4 ^ k := lt_of_lt_of_eq (q₁ qidx).isLt (congrArg (4 ^ ·) hw)
          refine ⟨hnext_lt, ?_, ?_⟩
          · change greedyBackwardState wpos k d hwpos hk1 q₁ p.val (Nat.le_of_lt p.isLt) / 4 ^ k =
              greedyBackwardState wpos k d hwpos hk1 q₁ (p.val + 1) p.isLt
            rw [hbw, Nat.mul_comm _ (4 ^ k), Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hq1_lt,
              add_zero]
          · change greedyBackwardState wpos k d hwpos hk1 q₁ p.val (Nat.le_of_lt p.isLt) % 4 ^ k =
              (q₁ qidx).val
            rw [hbw, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hq1_lt]
    rw [Finset.sum_eq_single π₀]
    · rw [ite_eq_left hπ₀_cond, ite_eq_left rfl]
    · intro π _ hne; exact ite_eq_right fun hc => hne (funext fun t => Fin.ext ((hunique π hc).2 t))
    · intro hnot; exact absurd (Finset.mem_univ π₀) hnot
  · rw [ite_eq_right hq]
    exact Finset.sum_eq_zero fun π _ => ite_eq_right fun hc => hq (hunique π hc).1

/-- `greedyImmWordPoly F wpos k d` is set-multilinear on `Finset.univ : Finset (Fin d)`. -/
theorem greedyImmWordPoly_isSetMultilinearOn (F : Type) [CommSemiring F] (wpos k d : Nat) :
    IsSetMultilinearOn (greedyTwoWeightWord wpos k d) Finset.univ (greedyImmWordPoly F wpos k d) := by
  have : NeZero (4 ^ (2 * k)) := ⟨by positivity⟩
  have hdef : greedyImmWordPoly F wpos k d =
      MvPolynomial.aeval (optVarEval (greedyImmToWordVarOpt wpos k d (4 ^ (2 * k))))
        (immPoly F (4 ^ (2 * k)) d) := rfl
  rw [hdef, immPoly_eq_sum_paths, map_sum]
  have hsum : ∀ S : Finset (Fin (d + 1) → Fin (4 ^ (2 * k))),
      IsSetMultilinearOn (greedyTwoWeightWord wpos k d) Finset.univ
        (∑ π ∈ S, MvPolynomial.aeval (optVarEval (greedyImmToWordVarOpt wpos k d (4 ^ (2 * k))))
          (if IsIMMPath π then MvPolynomial.monomial (pathExp π) (1 : F) else 0)) := fun S => by
    induction S using Finset.induction_on with
    | empty =>
        rw [Finset.sum_empty]
        exact isSetMultilinearOn_zero (R := F) (greedyTwoWeightWord wpos k d) Finset.univ
    | insert π tl hnot ih =>
        rw [Finset.sum_insert hnot]
        refine isSetMultilinearOn_add ?_ ih
        by_cases hp : IsIMMPath π
        · rw [ite_eq_left hp, ← prod_genMat_eq_monomial F π, map_prod]
          have hlayer : ∀ (ls : List (Fin d)), ls.Nodup →
              IsSetMultilinearOn (greedyTwoWeightWord wpos k d) ls.toFinset
                (ls.map fun p =>
                  MvPolynomial.aeval (optVarEval (R := F) (greedyImmToWordVarOpt wpos k d (4 ^ (2 * k))))
                    (genMat F (4 ^ (2 * k)) d p (π p.castSucc) (π p.succ))).prod := fun ls => by
            induction ls with
            | nil =>
                intro _; simpa [MvPolynomial.C_1] using
                  isSetMultilinearOn_C (R := F) (greedyTwoWeightWord wpos k d) 1
            | cons p tl' iht =>
                intro hnd; rcases List.nodup_cons.mp hnd with ⟨hpnot, hnd_tl⟩
                simp only [List.toFinset_cons, List.map_cons, List.prod_cons]
                have hdisj : Disjoint ({p} : Finset (Fin d)) tl'.toFinset := by
                  rw [Finset.disjoint_singleton_left, List.mem_toFinset]; exact hpnot
                have hsingle : IsSetMultilinearOn (greedyTwoWeightWord wpos k d) {p}
                    (MvPolynomial.aeval (optVarEval (R := F) (greedyImmToWordVarOpt wpos k d (4 ^ (2 * k))))
                      (genMat F (4 ^ (2 * k)) d p (π p.castSucc) (π p.succ))) := by
                  simp only [genMat, MvPolynomial.aeval_X]
                  rcases greedyOptVarEval_eq_zero_or_X F wpos k d (4 ^ (2 * k)) p
                      (π p.castSucc) (π p.succ) with h0 | ⟨a, ha⟩
                  · rw [h0]; exact isSetMultilinearOn_zero _ _
                  · rw [ha]; exact isSetMultilinearOn_X (greedyTwoWeightWord wpos k d) p a
                rw [← Finset.singleton_union]; exact isSetMultilinearOn_mul hdisj hsingle (iht hnd_tl)
          have hfin := hlayer (List.finRange d) (List.nodup_finRange d)
          have htoFin : (List.finRange d).toFinset = Finset.univ := by ext p; simp
          rw [htoFin] at hfin
          have hprod_eq : (∏ p : Fin d,
              MvPolynomial.aeval (optVarEval (R := F) (greedyImmToWordVarOpt wpos k d (4 ^ (2 * k))))
                (genMat F (4 ^ (2 * k)) d p (π p.castSucc) (π p.succ))) =
              ((List.finRange d).map fun p =>
                MvPolynomial.aeval (optVarEval (R := F) (greedyImmToWordVarOpt wpos k d (4 ^ (2 * k))))
                  (genMat F (4 ^ (2 * k)) d p (π p.castSucc) (π p.succ))).prod := by
            rw [← List.ofFn_eq_map, List.prod_ofFn]
          rw [hprod_eq]; exact hfin
        · rw [ite_eq_right hp, map_zero]; exact isSetMultilinearOn_zero _ _
  exact hsum Finset.univ

/-- **BDS '22 Greedy `IMM` Projection (`bds22_lemma5_greedy_imm_proj`, Lemma 5):**
Over every field `F`, for `1 ≤ wpos ≤ k` and any `d`, `greedyImmWordPoly F wpos k d` is
set-multilinear on `Finset.univ` and satisfies
`(1 / 2) ^ (2 * k) ≤ evalImbalancedRelRank F (greedyTwoWeightWord wpos k d) Finset.univ
(greedyImmWordPoly F wpos k d)`. -/
theorem bds22_lemma5_greedy_imm_proj (F : Type) [Field F] {wpos k d : Nat}
    (hwpos : 1 ≤ wpos) (hwk : wpos ≤ k) :
    IsSetMultilinearOn (greedyTwoWeightWord wpos k d) Finset.univ (greedyImmWordPoly F wpos k d) ∧
      (1 / 2 : ℚ) ^ (2 * k) ≤
        evalImbalancedRelRank F (greedyTwoWeightWord wpos k d) Finset.univ
          (greedyImmWordPoly F wpos k d) := by
  refine ⟨greedyImmWordPoly_isSetMultilinearOn F wpos k d, ?_⟩
  have hk1 : 1 ≤ k := hwpos.trans hwk
  have hw := greedyTwoWeightWord_isNonzero (d := d) hwpos hk1
  have hrank : (imbalPDMatrix (greedyTwoWeightWord wpos k d) Finset.univ
      (greedyImmWordPoly F wpos k d)).rank =
      2 ^ (2 * negWeight (greedyTwoWeightWord wpos k d) Finset.univ) := by
    refine le_antisymm ?_ ?_
    · exact (Matrix.rank_le_card_width _).trans_eq (card_negMono _ _)
    · have hsub := greedyImmWordPoly_matched_submatrix_eq_one F hwpos hwk (d := d)
      have hle := Matrix.rank_submatrix_le
        (imbalPDMatrix (greedyTwoWeightWord wpos k d) Finset.univ (greedyImmWordPoly F wpos k d))
        (greedyMatchedPosMono wpos k d hwpos hk1) id
      rw [hsub, Matrix.rank_one, card_negMono] at hle; exact hle
  unfold evalImbalancedRelRank; rw [hrank]
  have htot := totalAbsWeight_eq_pos_add_neg hw Finset.univ
  have hsgn := signedWeight_eq_pos_sub_neg hw Finset.univ
  have hpre := greedyPrefixSum_eq_signedWeight (wpos := wpos) (k := k) (d := d)
  have hrel : 2 * negWeight (greedyTwoWeightWord wpos k d) Finset.univ + greedyPrefixSum wpos k d =
      totalAbsWeight (greedyTwoWeightWord wpos k d) Finset.univ := by omega
  have hval : ((2 ^ (2 * negWeight (greedyTwoWeightWord wpos k d) Finset.univ) : Nat) : ℚ) /
      (2 : ℚ) ^ totalAbsWeight (greedyTwoWeightWord wpos k d) Finset.univ =
      (1 / 2 : ℚ) ^ greedyPrefixSum wpos k d := by
    rw [← hrel, pow_add]; push_cast
    have hne : (2 : ℚ) ^ (2 * negWeight (greedyTwoWeightWord wpos k d) Finset.univ) ≠ 0 := by positivity
    rw [div_mul_eq_div_div, div_self hne, one_div_pow]
  rw [hval]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_of_lt (greedyPrefixSum_lt hwpos hwk d))

/-! ## Section 2: `Theorems 1–3` & `Corollary 4` (`F(Δ) - 1`, `F(2Δ) - 1`, & `γ`-Barrier) -/

/-- **BDS '22 Set-Multilinear Lower Bound (`bds22_theorem2_setMultilin_lb`, Theorem 2):**
Over every field `F`, for `Δ ≥ 2`, `λ ≥ 3`, `d ≥ 1` with `λ ^ G(Δ) ≤ 8 * d`, and any `n` with
`8 * bdsQ Δ λ ≤ ⌊log_2 n⌋` (`[BDS22-E6]`), setting `k' = 2 * k = 2 * q * ⌊⌊log_2 n⌋ / (4q)⌋`
(`4^{k'} ≤ n`) and `w = greedyTwoWeightWord ((q - p) * mult) k d`, every product-depth-`≤ Δ`
well-formed `SetMultilinAlgCircuit F w` computing `c • greedyImmWordPoly` (`c ≠ 0`) obeys
`2 ^ ((k * λ) / 128) ≤ C.size ^ Δ * 2 ^ (2 * k)` (and `2 ^ ((k * λ) / 256) ≤ C.size ^ Δ` for
`λ ≥ 512`), improving `LST`'s `2^Δ - 1` strictly to `G(Δ) = F(Δ) - 1 < 2^Δ - 1`. -/
theorem bds22_theorem2_setMultilin_lb (F : Type) [Field F] {Δ lam d n : Nat}
    (hΔ : 2 ≤ Δ) (hlam : 3 ≤ lam) (hd : 1 ≤ d)
    (hd_large : lam ^ bdsG Δ ≤ 8 * d) (hn : 8 * bdsQ Δ lam ≤ Nat.log 2 n) :
    let q := bdsQ Δ lam; let p := bdsP Δ lam
    let mult := Nat.log 2 n / (4 * q); let k := q * mult; let wpos := (q - p) * mult
    Nat.log 2 n / 4 ≤ 2 * k ∧ 2 * k ≤ Nat.log 2 n / 2 ∧ 4 ^ (2 * k) ≤ n ∧
      bdsG Δ < 2 ^ Δ - 1 ∧
      ∀ (C : SetMultilinAlgCircuit F (greedyTwoWeightWord wpos k d)),
        C.WellFormed → C.prodDepth ≤ Δ → C.wireSet C.out = Finset.univ →
        ∀ {c : F}, c ≠ 0 → C.eval = c • greedyImmWordPoly F wpos k d →
        2 ^ ((k * lam) / 128) ≤ C.size ^ Δ * 2 ^ (2 * k) ∧
          (512 ≤ lam → 2 ^ ((k * lam) / 256) ≤ C.size ^ Δ) := by
  dsimp only
  set q := bdsQ Δ lam; set p := bdsP Δ lam; set mult := Nat.log 2 n / (4 * q)
  set k := q * mult; set wpos := (q - p) * mult
  have hq2 : 2 ≤ q := bdsQ_pos (by omega)
  obtain ⟨hmult2, hk_lo, hk_hi, h4n⟩ := bds22_e6_k_bounds hq2 hn
  have hmult : 1 ≤ mult := by omega
  have hp1 : 1 ≤ p := bdsP_pos (by omega)
  have h2pq : 2 * p ≤ q := two_mul_bdsP_le_bdsQ (by omega)
  have hwpos : 1 ≤ wpos := Nat.mul_pos (by omega) hmult
  have hwk : wpos ≤ k := Nat.mul_le_mul_right mult (Nat.sub_le q p)
  have hG_lt : bdsG Δ < 2 ^ Δ - 1 := by
    by_cases hΔ2 : Δ = 2
    · subst hΔ2; decide
    · exact bdsG_lt_two_pow_sub_one Δ (by omega)
  refine ⟨hk_lo, hk_hi, h4n, hG_lt, fun C hWF hpd hws {c} hc heval => ?_⟩
  have hout_lt : C.out < C.gates.length := by
    rcases hWF.2 with h0 | hlt_g
    · exfalso
      have hws0 : C.wireSet C.out = ∅ := by
        unfold SetMultilinAlgCircuit.wireSet
        simp [List.getElem?_eq_none (by omega : C.gates.length ≤ C.out)]
      rw [hws] at hws0
      have hmem : (⟨0, hd⟩ : Fin d) ∈ (∅ : Finset (Fin d)) := hws0 ▸ Finset.mem_univ _
      simp at hmem
    · exact hlt_g
  have hub := bds22_lemma7_relRank_ub F hΔ hlam hmult (greedyTwoWeightWord_vals (d := d))
    C hWF Δ (by omega) le_rfl C.out hout_lt hpd (by rw [hws, Finset.card_univ, Fintype.card_fin]; exact hd_large)
  have hlb := (bds22_lemma5_greedy_imm_proj F (d := d) hwpos hwk).2
  have hrel_eq : evalImbalancedRelRank F (greedyTwoWeightWord wpos k d) (C.wireSet C.out) (C.evalWire C.out) =
      evalImbalancedRelRank F (greedyTwoWeightWord wpos k d) Finset.univ (greedyImmWordPoly F wpos k d) := by
    rw [hws]; change evalImbalancedRelRank F _ _ C.eval = _
    rw [heval, evalImbalancedRelRank_smul_eq F _ _ hc]
  rw [hrel_eq] at hub
  have hcomb : (1 / 2 : ℚ) ^ (2 * k) ≤ (C.size : ℚ) ^ Δ * (1 / 2 : ℚ) ^ ((k * lam) / 128) :=
    hlb.trans hub
  have hq_nat : 2 ^ ((k * lam) / 128) ≤ C.size ^ Δ * 2 ^ (2 * k) := by
    have hmul : (2 : ℚ) ^ ((k * lam) / 128) ≤ (C.size : ℚ) ^ Δ * (2 : ℚ) ^ (2 * k) := by
      have h1 : (1 / 2 : ℚ) ^ (2 * k) * (2 : ℚ) ^ (2 * k) = 1 := by rw [← mul_pow]; norm_num
      have h2 : (1 / 2 : ℚ) ^ ((k * lam) / 128) * (2 : ℚ) ^ ((k * lam) / 128) = 1 := by
        rw [← mul_pow]; norm_num
      calc (2 : ℚ) ^ ((k * lam) / 128)
          = ((1 / 2 : ℚ) ^ (2 * k) * (2 : ℚ) ^ (2 * k)) * (2 : ℚ) ^ ((k * lam) / 128) := by
            rw [h1, one_mul]
        _ ≤ ((C.size : ℚ) ^ Δ * (1 / 2 : ℚ) ^ ((k * lam) / 128)) *
              ((2 : ℚ) ^ (2 * k) * (2 : ℚ) ^ ((k * lam) / 128)) := by
            nlinarith [show (0 : ℚ) ≤ (2 : ℚ) ^ (2 * k) * (2 : ℚ) ^ ((k * lam) / 128) by positivity]
        _ = (C.size : ℚ) ^ Δ * (2 : ℚ) ^ (2 * k) *
              ((1 / 2 : ℚ) ^ ((k * lam) / 128) * (2 : ℚ) ^ ((k * lam) / 128)) := by ring
        _ = (C.size : ℚ) ^ Δ * (2 : ℚ) ^ (2 * k) := by rw [h2, mul_one]
    exact_mod_cast hmul
  refine ⟨hq_nat, fun h512 => ?_⟩
  have hsplit : 2 * k + (k * lam) / 256 ≤ (k * lam) / 128 := by
    have h2k_le : 2 * k ≤ (k * lam) / 256 := by
      have h512k : 2 * 256 * k ≤ k * lam := by nlinarith
      omega
    omega
  have hprod : 2 ^ ((k * lam) / 256) * 2 ^ (2 * k) ≤ C.size ^ Δ * 2 ^ (2 * k) := calc
    2 ^ ((k * lam) / 256) * 2 ^ (2 * k) = 2 ^ (2 * k + (k * lam) / 256) := by
      rw [add_comm, pow_add]
    _ ≤ 2 ^ ((k * lam) / 128) := Nat.pow_le_pow_right (by norm_num) hsplit
    _ ≤ C.size ^ Δ * 2 ^ (2 * k) := hq_nat
  exact Nat.le_of_mul_le_mul_right hprod (by positivity)

/-- **BDS '22 Unrestricted Constant-Depth Lower Bound (`bds22_theorem1_general_circuit_lb`, Theorem 1):**
Over every field `F` with `HasInvertibleUpTo F d`, for `Δ ≥ 1`, `λ ≥ 3`, `d ≥ 1` with
`λ ^ G(2Δ) ≤ 8 * d` and `8 * bdsQ (2Δ) λ ≤ ⌊log_2 n⌋` (`[BDS22-E6]`), every well-formed
unrestricted product-depth-`≤ Δ` circuit computing `immPoly F n d` satisfies
`2 ^ ((k * λ) / 128) ≤ (lstConvOverhead d * C.wireSize) ^ (2 * Δ) * 2 ^ (2 * k)` (and
`2 ^ ((k * λ) / 512) ≤ C.wireSize ^ (2 * Δ)` whenever `512 ≤ λ` and overhead fits), tightening
`LST`'s `4^Δ - 1` strictly to `G(2Δ) = F(2Δ) - 1 < 2^(2Δ) - 1`. -/
theorem bds22_theorem1_general_circuit_lb (F : Type) [Field F] {Δ lam d n : Nat}
    (hinv : HasInvertibleUpTo F d) (hΔ : 1 ≤ Δ) (hlam : 3 ≤ lam) (hd : 1 ≤ d)
    (hd_large : lam ^ bdsG (2 * Δ) ≤ 8 * d) (hn : 8 * bdsQ (2 * Δ) lam ≤ Nat.log 2 n) :
    have : NeZero n := ⟨by
      have hqp := bdsQ_pos (Δ := 2 * Δ) (by omega : 1 ≤ lam)
      intro h0; simp [h0] at hn; omega⟩
    let q := bdsQ (2 * Δ) lam
    let mult := Nat.log 2 n / (4 * q); let k := q * mult
    4 ^ (2 * k) ≤ n ∧ bdsG (2 * Δ) < 2 ^ (2 * Δ) - 1 ∧
      ∀ (C : ConstDepthAlgCircuit F (d * (n * n))),
        C.WellFormed → C.prodDepth ≤ Δ → C.eval = immPoly F n d →
        2 ^ ((k * lam) / 128) ≤ (lstConvOverhead d * C.wireSize) ^ (2 * Δ) * 2 ^ (2 * k) ∧
          (512 ≤ lam → lstConvOverhead d ^ (2 * Δ) ≤ 2 ^ ((k * lam) / 512) →
            2 ^ ((k * lam) / 512) ≤ C.wireSize ^ (2 * Δ)) := by
  have hqp : 2 ≤ bdsQ (2 * Δ) lam := bdsQ_pos (by omega)
  have hn_ne : n ≠ 0 := by intro h0; simp [h0] at hn; omega
  have : NeZero n := ⟨hn_ne⟩
  dsimp only
  set q := bdsQ (2 * Δ) lam; set p := bdsP (2 * Δ) lam; set mult := Nat.log 2 n / (4 * q)
  set k := q * mult; set wpos := (q - p) * mult
  have hp1 : 1 ≤ p := bdsP_pos (by omega)
  have h2pq : 2 * p ≤ q := two_mul_bdsP_le_bdsQ (by omega)
  have hmult : 2 ≤ mult := (bds22_e6_k_bounds (bdsQ_pos (by omega)) hn).1
  have hwpos : 1 ≤ wpos := Nat.mul_pos (by omega) (by omega)
  have hwk : wpos ≤ k := Nat.mul_le_mul_right mult (Nat.sub_le q p)
  have hthm2 := bds22_theorem2_setMultilin_lb F (by omega : 2 ≤ 2 * Δ) hlam hd hd_large hn
  refine ⟨hthm2.2.2.1, hthm2.2.2.2.1, fun C hWF hpd heval => ?_⟩
  obtain ⟨C_sm, hWF_sm, hpd_sm, hws_sm, heval_sm, hsize_sm⟩ :=
    lst_depthDelta_to_setMultilinear hinv (greedyImmToWordVarOpt wpos k d n) C hWF
  have hsm_eval : C_sm.eval = (1 : F) • greedyImmWordPoly F wpos k d := by
    rw [heval_sm, heval, optVarEval_greedyImmToWordVarOpt_immPoly F hwpos hwk hthm2.2.2.1, one_smul]
    exact setMultilinPart_eq_self (greedyImmWordPoly_isSetMultilinearOn F wpos k d)
  have hlb := hthm2.2.2.2.2 C_sm hWF_sm (hpd_sm.trans (Nat.mul_le_mul_left 2 hpd)) hws_sm
    one_ne_zero hsm_eval
  have hsz_pow : C_sm.size ^ (2 * Δ) ≤ (lstConvOverhead d * C.wireSize) ^ (2 * Δ) :=
    Nat.pow_le_pow_left hsize_sm (2 * Δ)
  have hmain : 2 ^ ((k * lam) / 128) ≤ (lstConvOverhead d * C.wireSize) ^ (2 * Δ) * 2 ^ (2 * k) :=
    hlb.1.trans (Nat.mul_le_mul_right _ hsz_pow)
  refine ⟨hmain, fun h512 hov => ?_⟩
  have h256 : 2 ^ ((k * lam) / 256) ≤ (lstConvOverhead d * C.wireSize) ^ (2 * Δ) :=
    (hlb.2 h512).trans hsz_pow
  have hsplit : (k * lam) / 512 + (k * lam) / 512 ≤ (k * lam) / 256 := by omega
  have hmul_le : 2 ^ ((k * lam) / 512) * 2 ^ ((k * lam) / 512) ≤
      2 ^ ((k * lam) / 512) * C.wireSize ^ (2 * Δ) := by
    calc 2 ^ ((k * lam) / 512) * 2 ^ ((k * lam) / 512)
        = 2 ^ ((k * lam) / 512 + (k * lam) / 512) := (pow_add _ _ _).symm
      _ ≤ 2 ^ ((k * lam) / 256) := Nat.pow_le_pow_right (by norm_num) hsplit
      _ ≤ lstConvOverhead d ^ (2 * Δ) * C.wireSize ^ (2 * Δ) := by rwa [← mul_pow]
      _ ≤ 2 ^ ((k * lam) / 512) * C.wireSize ^ (2 * Δ) := Nat.mul_le_mul_right _ hov
  exact Nat.le_of_mul_le_mul_left hmul_le (by positivity)

/-- Greedy balanced signed word `w i = ±(s i)` with `|w Finset.univ| ≤ max_i s i` (`[BDS22-E5]`). -/
def greedySignedWord {d : Nat} (s : Fin d → Nat) : WordSig d := fun i =>
  if greedySignedPrefix s i.val ≤ 0 then (s i : ℤ) else -(s i : ℤ)

/-- `greedySignedPrefix s d = signedWeight (greedySignedWord s) Finset.univ`. -/
theorem greedySignedPrefix_eq_signedWeight {d : Nat} (s : Fin d → Nat) :
    greedySignedPrefix s d = signedWeight (greedySignedWord s) Finset.univ := by
  have hgen : ∀ t ≤ d, greedySignedPrefix s t =
      ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < t), greedySignedWord s i := by
    intro t
    induction t with
    | zero =>
        intro _
        have h0 : Finset.univ.filter (fun i : Fin d => i.val < 0) = ∅ := by ext i; simp
        rw [h0, Finset.sum_empty]; rfl
    | succ t ih =>
        intro ht
        let k0 : Fin d := ⟨t, by omega⟩
        have hins : Finset.univ.filter (fun i : Fin d => i.val < t + 1) =
            insert k0 (Finset.univ.filter (fun i : Fin d => i.val < t)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, k0]
          omega
        have hnot : k0 ∉ Finset.univ.filter (fun i : Fin d => i.val < t) := by
          simp [k0]
        rw [hins, Finset.sum_insert hnot, ← ih (by omega), greedySignedPrefix,
          dite_eq_left (by omega : t < d), greedySignedWord]
        change (if greedySignedPrefix s t ≤ 0 then greedySignedPrefix s t + (s k0 : ℤ)
            else greedySignedPrefix s t - (s k0 : ℤ)) =
          (if greedySignedPrefix s k0.val ≤ 0 then (s k0 : ℤ) else -(s k0 : ℤ)) +
            greedySignedPrefix s t
        have hk0v : k0.val = t := rfl
        rw [hk0v]; split_ifs <;> ring
  have hfull : Finset.univ.filter (fun i : Fin d => i.val < d) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ => i.isLt
  rw [hgen d (le_refl d), hfull]; rfl

/-- Distinct value count of `greedySignedWord s` is at most `2 * γ` when `s` has `≤ γ` values. -/
theorem greedySignedWord_image_card_le {d γ : Nat} {s : Fin d → Nat}
    (hγ : (Finset.univ.image s).card ≤ γ) :
    (Finset.univ.image (greedySignedWord s)).card ≤ 2 * γ := by
  classical
  have hsub : Finset.univ.image (greedySignedWord s) ⊆
      Finset.univ.image (fun i => (s i : ℤ)) ∪ Finset.univ.image (fun i => -(s i : ℤ)) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
    unfold greedySignedWord; split_ifs
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  have hc1 : (Finset.univ.image (fun i : Fin d => (s i : ℤ))).card ≤ (Finset.univ.image s).card := by
    have : Finset.univ.image (fun i : Fin d => (s i : ℤ)) = (Finset.univ.image s).image Int.ofNat := by
      ext x; simp
    rw [this]; exact Finset.card_image_le
  have hc2 : (Finset.univ.image (fun i : Fin d => -(s i : ℤ))).card ≤ (Finset.univ.image s).card := by
    have : Finset.univ.image (fun i : Fin d => -(s i : ℤ)) =
        (Finset.univ.image s).image (fun n : Nat => -(n : ℤ)) := by ext x; simp
    rw [this]; exact Finset.card_image_le
  exact ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans (by omega)

/-- **BDS '22 Multi-Size Rank-Maximality Theorem (`bds22_theorem3_multiSize_barrier`, Theorem 3,
`[BDS22-E4, E5, E7]`):**
Given `s : Fin d → Nat` (`1 ≤ s i ≤ k` with `≤ γ` distinct sizes):
1. `greedySignedWord s` achieves `|w i| = s i`, `|w Finset.univ| ≤ k`, `#(image w) ≤ 2γ`, and
   exact relative rank `(1/2)^|w Finset.univ| ≥ (1/2)^k` at sizes `P_Δ` (`1 ≤ Δ`) and `Q_Δ`
   (`2 ≤ Δ`, `[BDS22-E4]`).
2. For any `n`-rounded word `w` (`0 < greedySignedWord s i ↔ 0 < w i`, `s i ≤ |w i| ≤ s i + 1`)
   with `d ≤ ⌊log_2 n⌋ / 4` (`[BDS22-E7]`), `|w Finset.univ| ≤ k + d` and `Claim 21` yields
   depth-`≤ Δ` circuits of sizes `P_Δ` (`1 ≤ Δ`) and `Q_Δ` (`2 ≤ Δ`) achieving
   `evalImbalancedRelRank F w Finset.univ C.eval ≥ (1 / 2) ^ (k + 3 * d)`. -/
theorem bds22_theorem3_multiSize_barrier (F : Type) [Field F] {d k γ : Nat} (hk : 1 ≤ k)
    (s : Fin d → Nat) (hs : ∀ i, 1 ≤ s i ∧ s i ≤ k) (hγ : (Finset.univ.image s).card ≤ γ) :
    let w0 := greedySignedWord s
    (∀ i : Fin d, (w0 i).natAbs = s i) ∧ (signedWeight w0 Finset.univ).natAbs ≤ k ∧
      (Finset.univ.image w0).card ≤ 2 * γ ∧
      (∀ Δ R : Nat, 1 ≤ Δ → 3 ≤ R → (max 1 d : ℚ) ≤ (R : ℚ) ^ bdsG Δ →
        ∃ C : SetMultilinAlgCircuit F w0,
          C.WellFormed ∧ C.wireSet C.out = Finset.univ ∧ C.prodDepth ≤ Δ ∧
          C.size ≤ max 1 d ^ Δ * 2 ^ (62 * k * max 1 (2 * γ) * Δ * R) ∧
          (1 / 2 : ℚ) ^ k ≤ evalImbalancedRelRank F w0 Finset.univ C.eval) ∧
      (∀ Δ Rprev : Nat, 2 ≤ Δ → 3 ≤ Rprev → (max 1 d : ℚ) ≤ (Rprev : ℚ) ^ bdsG (Δ - 1) →
        ∃ C : SetMultilinAlgCircuit F w0,
          C.WellFormed ∧ C.wireSet C.out = Finset.univ ∧ C.prodDepth ≤ Δ ∧
          C.size ≤ max 1 d ^ Δ * 2 ^ (12 * k * (Δ - 1) * Rprev + 12 * (2 * γ) * k + 2) ∧
          (1 / 2 : ℚ) ^ k ≤ evalImbalancedRelRank F w0 Finset.univ C.eval) ∧
      (∀ (n : Nat) (w : WordSig d), d ≤ Nat.log 2 n / 4 → IsNonzeroWord w →
        (∀ i : Fin d, 0 < w0 i ↔ 0 < w i) →
        (∀ i : Fin d, (w0 i).natAbs ≤ (w i).natAbs ∧ (w i).natAbs ≤ (w0 i).natAbs + 1) →
        (signedWeight w Finset.univ).natAbs ≤ k + d ∧
          (∀ Δ R : Nat, 1 ≤ Δ → 3 ≤ R → (max 1 d : ℚ) ≤ (R : ℚ) ^ bdsG Δ →
            ∃ C : SetMultilinAlgCircuit F w,
              C.WellFormed ∧ C.wireSet C.out = Finset.univ ∧ C.prodDepth ≤ Δ ∧
              C.size ≤ max 1 d ^ Δ * 2 ^ (62 * k * max 1 (2 * γ) * Δ * R) ∧
              (1 / 2 : ℚ) ^ (k + 3 * d) ≤ evalImbalancedRelRank F w Finset.univ C.eval) ∧
          (∀ Δ Rprev : Nat, 2 ≤ Δ → 3 ≤ Rprev → (max 1 d : ℚ) ≤ (Rprev : ℚ) ^ bdsG (Δ - 1) →
            ∃ C : SetMultilinAlgCircuit F w,
              C.WellFormed ∧ C.wireSet C.out = Finset.univ ∧ C.prodDepth ≤ Δ ∧
              C.size ≤ max 1 d ^ Δ * 2 ^ (12 * k * (Δ - 1) * Rprev + 12 * (2 * γ) * k + 2) ∧
              (1 / 2 : ℚ) ^ (k + 3 * d) ≤ evalImbalancedRelRank F w Finset.univ C.eval)) := by
  dsimp only
  set w0 := greedySignedWord s
  have hw0_abs : ∀ i : Fin d, (w0 i).natAbs = s i := fun i => by
    unfold w0 greedySignedWord; split_ifs <;> simp
  have hw0_nz : IsNonzeroWord w0 := fun i => by have := (hs i).1; have := hw0_abs i; omega
  have hw0_S : (signedWeight w0 Finset.univ).natAbs ≤ k := by
    rw [← greedySignedPrefix_eq_signedWeight s]
    have hb := greedySignedPrefix_abs_le hs d; omega
  have hw0_γ : (Finset.univ.image w0).card ≤ 2 * γ := greedySignedWord_image_card_le hγ
  have hbound : ∀ i ∈ (Finset.univ : Finset (Fin d)), 1 ≤ (w0 i).natAbs ∧ (w0 i).natAbs ≤ k :=
    fun i _ => by rw [hw0_abs i]; exact hs i
  obtain ⟨hPF, hQF⟩ := bds22_claim15_multiWeight_formula F hk hw0_nz Finset.univ hbound hw0_γ hw0_S
  have hcard : (Finset.univ : Finset (Fin d)).card = d := Fintype.card_fin d
  refine ⟨hw0_abs, hw0_S, hw0_γ, fun Δ R hΔ hR hdR => ?_, fun Δ Rprev hΔ hR hdR => ?_,
      fun n w _ hwnz hsign habs => ?_⟩
  · obtain ⟨fml, hwf, hbs, hpd, hsz, hrk⟩ := hPF Δ R hΔ hR hdR
    have hc := bds22Formula_toCircuit_spec fml hwf
    refine ⟨fml.toCircuit, hc.1, hc.2.2.2.2.trans hbs, hc.2.2.2.1.trans_le hpd,
      by rw [hcard] at hsz; exact hc.2.1.le.trans hsz, ?_⟩
    rw [hc.2.2.1, hrk]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hw0_S
  · obtain ⟨fml, hwf, hbs, hpd, hsz, hrk⟩ := hQF Δ Rprev hΔ hR hdR
    have hc := bds22Formula_toCircuit_spec fml hwf
    refine ⟨fml.toCircuit, hc.1, hc.2.2.2.2.trans hbs, hc.2.2.2.1.trans_le hpd,
      by rw [hcard] at hsz; exact hc.2.1.le.trans hsz, ?_⟩
    rw [hc.2.2.1, hrk]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hw0_S
  · have hsw_w : (signedWeight w Finset.univ).natAbs ≤ k + d := by
      have hdiff : (signedWeight w Finset.univ - signedWeight w0 Finset.univ).natAbs ≤ d := by
        unfold signedWeight; rw [← Finset.sum_sub_distrib]
        have htri : ∀ t : Finset (Fin d),
            (∑ i ∈ t, (w i - w0 i)).natAbs ≤ ∑ i ∈ t, (w i - w0 i).natAbs := by
          intro t; induction t using Finset.induction_on with
          | empty => simp
          | @insert x t hxt iht =>
              rw [Finset.sum_insert hxt, Finset.sum_insert hxt]
              exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left iht _)
        calc (∑ i : Fin d, (w i - w0 i)).natAbs ≤ ∑ i : Fin d, (w i - w0 i).natAbs := htri Finset.univ
          _ ≤ ∑ _i : Fin d, 1 := Finset.sum_le_sum fun i _ => by
              have h1 := (hsign i).1; have h2 := (hsign i).2; have h3 := (habs i).1; have h4 := (habs i).2
              have h5 := hw0_nz i; have h6 := hwnz i; omega
          _ = d := by simp
      omega
    have hpow_tot : ∀ (rk : ℚ), (1 / 2 : ℚ) ^ (signedWeight w Finset.univ).natAbs * (1 / 2 : ℚ) ^ (2 * d) ≤ rk →
        (1 / 2 : ℚ) ^ (k + 3 * d) ≤ rk := fun rk hrk => by
      have hk3 : (1 / 2 : ℚ) ^ (k + 3 * d) ≤
          (1 / 2 : ℚ) ^ (signedWeight w Finset.univ).natAbs * (1 / 2 : ℚ) ^ (2 * d) := by
        rw [← pow_add]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      exact hk3.trans hrk
    refine ⟨hsw_w, fun Δ R hΔ hR hdR => ?_, fun Δ Rprev hΔ hR hdR => ?_⟩
    · obtain ⟨fml, hwf, hbs, hpd, hsz, hrk⟩ := hPF Δ R hΔ hR hdR
      obtain ⟨C, hCW, hCws, hCpd, hCsz, hCrk⟩ := bds22_claim21_round4 F hw0_nz hwnz hsign habs
        fml hwf hbs hrk.ge
      rw [hcard] at hsz
      exact ⟨C, hCW, hCws, hCpd.trans hpd, hCsz.trans hsz, hpow_tot _ hCrk⟩
    · obtain ⟨fml, hwf, hbs, hpd, hsz, hrk⟩ := hQF Δ Rprev hΔ hR hdR
      obtain ⟨C, hCW, hCws, hCpd, hCsz, hCrk⟩ := bds22_claim21_round4 F hw0_nz hwnz hsign habs
        fml hwf hbs hrk.ge
      rw [hcard] at hsz
      exact ⟨C, hCW, hCws, hCpd.trans hpd, hCsz.trans hsz, hpow_tot _ hCrk⟩

/-- **BDS '22 Relative-Rank Impossibility Barrier (`bds22_corollary4_relative_rank_barrier`,
Corollary 4):**
Any universal depth-`Δ` relative-rank ceiling `evalImbalancedRelRank F w Finset.univ C.eval ≤
C.size ^ Δ * (1 / 2) ^ M` over balanced `γ`-multiplicity weights `w` (`s i ≤ |w i| ≤ s i + 1`)
is capped by `2 ^ M ≤ P_Δ ^ Δ * 2 ^ (k + 3 * d)` (`Δ ≥ 1`) and `2 ^ M ≤ Q_Δ ^ Δ * 2 ^ (k + 3 * d)`
(`Δ ≥ 2`, `[BDS22-E4]`), barring relative-rank proofs from proving larger lower bounds. -/
theorem bds22_corollary4_relative_rank_barrier (F : Type) [Field F] {d k γ Δ M : Nat}
    (hk : 1 ≤ k) (s : Fin d → Nat) (hs : ∀ i, 1 ≤ s i ∧ s i ≤ k)
    (hγ : (Finset.univ.image s).card ≤ γ) {n : Nat} {w : WordSig d}
    (hd_log : d ≤ Nat.log 2 n / 4) (hwnz : IsNonzeroWord w)
    (hsign : ∀ i : Fin d, 0 < greedySignedWord s i ↔ 0 < w i)
    (habs : ∀ i : Fin d, (greedySignedWord s i).natAbs ≤ (w i).natAbs ∧
      (w i).natAbs ≤ (greedySignedWord s i).natAbs + 1)
    (hrel : ∀ C : SetMultilinAlgCircuit F w,
      C.WellFormed → C.prodDepth ≤ Δ → C.wireSet C.out = Finset.univ →
      evalImbalancedRelRank F w Finset.univ C.eval ≤ (C.size : ℚ) ^ Δ * (1 / 2 : ℚ) ^ M) :
    (∀ R : Nat, 1 ≤ Δ → 3 ≤ R → (max 1 d : ℚ) ≤ (R : ℚ) ^ bdsG Δ →
      2 ^ M ≤ (max 1 d ^ Δ * 2 ^ (62 * k * max 1 (2 * γ) * Δ * R)) ^ Δ * 2 ^ (k + 3 * d)) ∧
    (∀ Rprev : Nat, 2 ≤ Δ → 3 ≤ Rprev → (max 1 d : ℚ) ≤ (Rprev : ℚ) ^ bdsG (Δ - 1) →
      2 ^ M ≤ (max 1 d ^ Δ * 2 ^ (12 * k * (Δ - 1) * Rprev + 12 * (2 * γ) * k + 2)) ^ Δ *
        2 ^ (k + 3 * d)) := by
  have hthm3 := (bds22_theorem3_multiSize_barrier F hk s hs hγ).2.2.2.2.2 n w hd_log hwnz hsign habs
  have cancel_pow : ∀ S : Nat,
      ((1 / 2 : ℚ) ^ (k + 3 * d) ≤ (S : ℚ) ^ Δ * (1 / 2 : ℚ) ^ M) →
      2 ^ M ≤ S ^ Δ * 2 ^ (k + 3 * d) := fun S hq => by
    have h1 : (1 / 2 : ℚ) ^ (k + 3 * d) * (2 : ℚ) ^ (k + 3 * d) = 1 := by rw [← mul_pow]; norm_num
    have h2 : (1 / 2 : ℚ) ^ M * (2 : ℚ) ^ M = 1 := by rw [← mul_pow]; norm_num
    have hmul : (2 : ℚ) ^ M ≤ (S : ℚ) ^ Δ * (2 : ℚ) ^ (k + 3 * d) := by
      calc (2 : ℚ) ^ M = ((1 / 2 : ℚ) ^ (k + 3 * d) * (2 : ℚ) ^ (k + 3 * d)) * (2 : ℚ) ^ M := by
            rw [h1, one_mul]
        _ ≤ ((S : ℚ) ^ Δ * (1 / 2 : ℚ) ^ M) * ((2 : ℚ) ^ (k + 3 * d) * (2 : ℚ) ^ M) := by
            nlinarith [show (0 : ℚ) ≤ (2 : ℚ) ^ (k + 3 * d) * (2 : ℚ) ^ M by positivity]
        _ = (S : ℚ) ^ Δ * (2 : ℚ) ^ (k + 3 * d) * ((1 / 2 : ℚ) ^ M * (2 : ℚ) ^ M) := by ring
        _ = (S : ℚ) ^ Δ * (2 : ℚ) ^ (k + 3 * d) := by rw [h2, mul_one]
    exact_mod_cast hmul
  refine ⟨fun R hΔ hR hdR => ?_, fun Rprev hΔ hR hdR => ?_⟩
  · obtain ⟨C, hWF, hws, hpd, hsz, hcrk⟩ := hthm3.2.1 Δ R hΔ hR hdR
    refine (cancel_pow C.size (hcrk.trans (hrel C hWF hpd hws))).trans ?_
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hsz Δ)
  · obtain ⟨C, hWF, hws, hpd, hsz, hcrk⟩ := hthm3.2.2 Δ Rprev hΔ hR hdR
    refine (cancel_pow C.size (hcrk.trans (hrel C hWF hpd hws))).trans ?_
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hsz Δ)

end PNP.BDS22RelativeRankBarrierCore
