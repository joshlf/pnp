/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import PNP.AW93CHEquivAndScalingCore

/-!
# Allender–Wagner (1993): Toda–Torán Polynomial Hierarchy Collapse (`PH ⊆ BP·⊕P ⊆ P^{PP} ⊆ C_2^P`)

This module proves Flagship Theorem 3 of Allender & Wagner (1993),
*"Counting Hierarchies: Polynomial Time and Constant Depth Circuits"*
(`doi:10.1142/9789812794499_0035`), uniting Toda (1991) and Torán (1991) inside our clocked
`WordProg` / `OracleWordProg` complexity calculus:

1. **Closure laws for `⊕P` and `BP_{exp}`**: `P ⊆ ⊕P`, `co-⊕P = ⊕P`, many-one transducer closure
   `inParityP_precomp_trans`, `BP_{exp}·𝒞` complement closure, and `BP_{exp}·𝒞 ⊆ BP·𝒞`.
2. **Valiant–Vazirani isolation (`ph_subset_bpExpParityP`)**: pairwise-independent affine hashing
   over `𝔽₂`, exact `Nat` Bonferroni isolation (`8 * #{h : |S ∩ h⁻¹(0)| = 1} ≥ H`), polynomial-length
   witness-product OR (`1 + ∏ (1 + #acc_q)`) inside `⊕P`, and union-bound inductive elimination
   yielding `PH ⊆ BP_{exp}·⊕P ⊆ BP·⊕P`.
3. **Toda's theorem (`bpParityP_subset_pWithPP` and `aw93_ph_collapse_into_p_pp_and_ch`)**:
   nonnegative modulus-amplifying polynomial `todaPoly y = 3 y^4 + 4 y^3`, exact witness-count
   realization via a complete `4`-ary BFS tree evaluated top-down in `WordProg.iterWit`, threshold
   language `Th_S ∈ PP`, and adaptive `OracleWordProg` binary search establishing
   `PH ⊆ BP_{exp}·⊕P ⊆ BP·⊕P ⊆ P^{PP} ⊆ C_2^P ⊆ CH ⊆ PSPACE`.
-/

namespace PNP.AW93TodaToranPHCollapseCore

open PNP.AW93CountingOperatorAndCHCore
open PNP.AW93ThresholdCircuitAndCHEquivCore
open PNP.AW93CHEquivAndScalingCore

/-! ## Section 1: Closure Laws for `⊕P` and `BP_{exp}` -/

/-- Every language in `P` belongs to `⊕P` (`P ⊆ ⊕P`). -/
theorem inP_subset_inParityP {L : Lang} (h : InP L) : InParityP L := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p, PolyBound.const 0, fun x => ?_⟩
  have hcnt : accCount p (PolyBound.const 0) x = if p.eval0 x [] = true then 1 else 0 := by
    unfold accCount
    change (Finset.univ.filter fun w : Fin 1 => p.eval0 x (bitsOfFin 0 w) = true).card = _
    have huniv : (Finset.univ : Finset (Fin 1)) = {⟨0, by decide⟩} := by
      ext i; fin_cases i; simp
    rw [huniv, Finset.filter_singleton]
    have hnil : bitsOfFin 0 ⟨0, by decide⟩ = [] := rfl
    rw [hnil]
    split_ifs <;> simp
  rw [hcnt, hp x]
  cases L x <;> decide

/-- `⊕P` is closed under complementation (`co-⊕P = ⊕P`). -/
theorem inParityP_compl_closed {L : Lang} (h : InParityP L) : InParityP (complLang L) := by
  obtain ⟨p, m, hp⟩ := h
  let m' : PolyBound := (PolyBound.const 1).add m
  let p' : WordProg :=
    .conj
      (WordProg.witAllFalse m' (.add (.const 1) (.poly m .inLen))
        (.sub .witLen (.add (.const 1) (.poly m .inLen))))
      (.ite (.witBit (.const 0))
        (WordProg.witAllFalse m (.const 1) (.poly m .inLen))
        (.subSlice (.const 0) .inLen (.const 1) (.poly m .inLen) p))
  refine ⟨p', m', fun x => ?_⟩
  let M := m.eval x.length
  let M' := m'.eval x.length
  have hM'ge : 1 + M ≤ M' := by
    have h1 := PolyBound.eval_add_ge (PolyBound.const 1) m x.length
    rw [PolyBound.eval_const] at h1
    exact h1
  let pad := M' - (1 + M)
  have hM' : M' = (1 + M) + pad := by dsimp only [pad]; omega
  let e : Fin (2 ^ M') ≃ (Fin 2 × Fin (2 ^ M)) × Fin (2 ^ pad) :=
    (Equiv.cast (congrArg (fun k => Fin (2 ^ k)) hM')).trans
      ((splitFinEquiv (1 + M) pad).trans
        (Equiv.prodCongr (splitFinEquiv 1 M) (Equiv.refl _)))
  have hBits : ∀ (b : Fin 2) (u : Fin (2 ^ M)) (q : Fin (2 ^ pad)),
      bitsOfFin M' (e.symm ((b, u), q)) =
        [decide (b.val = 1)] ++ bitsOfFin M u ++ bitsOfFin pad q := by
    intro b u q
    have hb : bitsOfFin 1 b = [decide (b.val = 1)] := by fin_cases b <;> rfl
    dsimp only [e]
    rw [Equiv.symm_trans_apply, Equiv.symm_trans_apply, Equiv.prodCongr_symm]
    simp only [Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.coe_refl, Prod.map_apply, id_eq]
    rw [bitsOfFin_equiv_cast_symm hM', bitsOfFin_splitFinEquiv_symm,
      bitsOfFin_splitFinEquiv_symm, hb]
  have hEval : ∀ (b : Fin 2) (u : Fin (2 ^ M)) (q : Fin (2 ^ pad)),
      p'.eval0 x (bitsOfFin M' (e.symm ((b, u), q))) =
        (decide (q.val = 0) &&
          if b.val = 1 then decide (u.val = 0) else p.eval0 x (bitsOfFin M u)) := by
    intro b u q
    let w := bitsOfFin M' (e.symm ((b, u), q))
    have hwEq : w = [decide (b.val = 1)] ++ bitsOfFin M u ++ bitsOfFin pad q := hBits b u q
    have hTrail : (WordProg.witAllFalse m' (.add (.const 1) (.poly m .inLen))
        (.sub .witLen (.add (.const 1) (.poly m .inLen)))).eval x w [] = decide (q.val = 0) := by
      have hwLen : w.length = M' := bitsOfFin_length _ _
      have hBnd : pad ≤ m'.eval (x.length + M') :=
        le_trans (Nat.sub_le _ _) (m'.eval_mono (by omega))
      rw [Bool.eq_iff_iff, WordProg.eval_witAllFalse _ _ _ _ _ _
        (by simpa [NatExpr.eval, hwLen, M, pad] using hBnd), decide_eq_true_eq]
      simp only [NatExpr.eval, hwLen]
      constructor
      · intro hall
        apply Nat.eq_of_testBit_eq; intro j; rw [Nat.zero_testBit]
        by_cases hj : j < pad
        · have h1 := hall j (by dsimp only [pad, M] at hj ⊢; exact hj)
          rw [hwEq, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by simp [M]; omega), List.length_append,
            List.length_singleton, bitsOfFin_length,
            show 1 + m.eval x.length + j - (1 + M) = j by dsimp only [M]; omega,
            bitsOfFin_getElem? pad q hj, Option.getD_some] at h1
          exact h1
        · exact Nat.testBit_eq_false_of_lt
            (lt_of_lt_of_le q.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
      · intro hq0 j hj
        rw [hwEq, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by simp [M]; omega), List.length_append,
          List.length_singleton, bitsOfFin_length,
          show 1 + m.eval x.length + j - (1 + M) = j by dsimp only [M]; omega,
          bitsOfFin_getElem? pad q (by dsimp only [pad, M]; exact hj),
          Option.getD_some, hq0, Nat.zero_testBit]
    simp only [p', WordProg.eval0, WordProg.eval]
    rw [hTrail]
    congr 1
    have hb0 : w.getD 0 false = decide (b.val = 1) := by rw [hwEq]; simp
    change (if w.getD 0 false = true then
        (WordProg.witAllFalse m (.const 1) (.poly m .inLen)).eval x w []
      else
        (WordProg.subSlice (.const 0) .inLen (.const 1) (.poly m .inLen) p).eval x w []) = _
    rw [hb0]
    fin_cases b
    · simp only [WordProg.eval, NatExpr.eval, List.drop_zero, List.take_length]
      have htk : (w.drop 1).take M = bitsOfFin M u := by
        rw [hwEq]
        simp [List.take_left' (bitsOfFin_length M u)]
      rw [htk]
      rfl
    · simp only [decide_true, ↓reduceIte]
      rw [Bool.eq_iff_iff, WordProg.eval_witAllFalse _ _ _ _ _ _ (by
        simp only [NatExpr.eval]; exact m.eval_mono (by omega)), decide_eq_true_eq]
      simp only [NatExpr.eval]
      constructor
      · intro hall
        apply Nat.eq_of_testBit_eq; intro j; rw [Nat.zero_testBit]
        by_cases hj : j < M
        · have h1 := hall j hj
          rw [hwEq, List.append_assoc, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by simp), List.length_singleton, Nat.add_sub_cancel_left,
            List.getElem?_append_left (by simp [hj]), bitsOfFin_getElem? M u hj,
            Option.getD_some] at h1
          exact h1
        · exact Nat.testBit_eq_false_of_lt
            (lt_of_lt_of_le u.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
      · intro hu0 j hj
        rw [hwEq, List.append_assoc, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by simp), List.length_singleton, Nat.add_sub_cancel_left,
          List.getElem?_append_left (by rw [bitsOfFin_length]; exact hj),
          bitsOfFin_getElem? M u hj, Option.getD_some, hu0, Nat.zero_testBit]
  have hCount : accCount p' m' x = accCount p m x + 1 := by
    unfold accCount
    have hbij : (Finset.univ.filter fun w : Fin (2 ^ M') => p'.eval0 x (bitsOfFin M' w) = true).card =
        (Finset.univ.filter fun t : (Fin 2 × Fin (2 ^ M)) × Fin (2 ^ pad) =>
          p'.eval0 x (bitsOfFin M' (e.symm t)) = true).card := by
      refine Finset.card_bij (fun w _ => e w) (fun w hw => ?_)
        (fun _ _ _ _ h => e.injective h) (fun t ht => ⟨e.symm t, ?_, e.apply_symm_apply t⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        simpa [e.symm_apply_apply] using hw
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        exact ht
    rw [show m'.eval x.length = M' from rfl, hbij, Finset.card_filter, Fintype.sum_prod_type]
    have hSumQ : ∀ bu : Fin 2 × Fin (2 ^ M),
        (∑ q : Fin (2 ^ pad), if p'.eval0 x (bitsOfFin M' (e.symm (bu, q))) = true then 1 else 0) =
        if (if bu.1.val = 1 then decide (bu.2.val = 0) else p.eval0 x (bitsOfFin M bu.2)) = true
        then 1 else 0 := by
      intro ⟨b, u⟩
      rw [← Finset.card_filter]
      by_cases hc : (if b.val = 1 then decide (u.val = 0) else p.eval0 x (bitsOfFin M u)) = true
      · simp only [hc, ↓reduceIte]
        have hsing : (Finset.univ.filter fun q : Fin (2 ^ pad) =>
            p'.eval0 x (bitsOfFin M' (e.symm ((b, u), q))) = true) = {⟨0, Nat.two_pow_pos _⟩} := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff, hEval b u q, hc, Bool.and_true, decide_eq_true_eq]
        rw [hsing, Finset.card_singleton]
      · have hif : (if (if b.val = 1 then decide (u.val = 0) else p.eval0 x (bitsOfFin M u)) = true
            then 1 else 0) = 0 := ite_eq_right_of_eq_false _ _ (eq_false hc)
        rw [hif]
        have hcF : (if b.val = 1 then decide (u.val = 0) else p.eval0 x (bitsOfFin M u)) = false := by
          cases h : (if b.val = 1 then decide (u.val = 0) else p.eval0 x (bitsOfFin M u))
          · rfl
          · exact (hc h).elim
        have hemp : (Finset.univ.filter fun q : Fin (2 ^ pad) =>
            p'.eval0 x (bitsOfFin M' (e.symm ((b, u), q))) = true) = ∅ := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rw [hEval b u q, hcF]
          simp
        rw [hemp, Finset.card_empty]
    simp_rw [hSumQ]
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    have h0 : (∑ u : Fin (2 ^ M),
        if (if (0 : Fin 2).val = 1 then decide (u.val = 0) else p.eval0 x (bitsOfFin M u)) = true
        then 1 else 0) =
        (Finset.univ.filter fun u : Fin (2 ^ M) => p.eval0 x (bitsOfFin M u) = true).card := by
      rw [Finset.card_filter]; simp
    have h1 : (∑ u : Fin (2 ^ M),
        if (if (1 : Fin 2).val = 1 then decide (u.val = 0) else p.eval0 x (bitsOfFin M u)) = true
        then 1 else 0) = 1 := by
      rw [← Finset.card_filter]
      have hsing : (Finset.univ.filter fun u : Fin (2 ^ M) =>
          (if (1 : Fin 2).val = 1 then decide (u.val = 0) else p.eval0 x (bitsOfFin M u)) = true) =
          {⟨0, Nat.two_pow_pos M⟩} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.val_one, ↓reduceIte, decide_eq_true_eq, Fin.ext_iff]
      rw [hsing, Finset.card_singleton]
    rw [h0, h1]
  rw [hCount, complLang]
  have hiff := hp x
  cases hLx : L x <;> simp only [hLx, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    false_iff, true_iff] at hiff ⊢ <;> omega

/-- `⊕P` is closed under polynomial-time many-one reductions (`WordTrans`) whose output length
expression depends only on `x`. -/
theorem inParityP_precomp_trans {L : Lang} (h : InParityP L) (f : WordTrans)
    (hfLen : ∀ x w env, f.outLenExpr.eval x w env = f.outLenExpr.eval x [] []) :
    InParityP (fun x => L (f.eval x)) := by
  obtain ⟨p, m, hp⟩ := h
  let m' : PolyBound := m.comp f.outBound
  let body : WordProg :=
    .conj
      (WordProg.witAllFalse PolyBound.idPlusOne (.poly m .inLen) (.sub .witLen (.poly m .inLen)))
      (.subSlice (.const 0) .inLen (.const 0) (.poly m .inLen) p)
  refine ⟨WordProg.precompTransKeepWit f body, m', fun x => ?_⟩
  let fx := f.eval x
  let K := m.eval fx.length
  let K' := m'.eval x.length
  have hKle : K ≤ K' := le_trans (m.eval_mono (f.eval_length_le x)) (m.eval_comp_ge f.outBound x.length)
  have hKsplit : K' = K + (K' - K) := by omega
  let e : Fin (2 ^ K') ≃ Fin (2 ^ K) × Fin (2 ^ (K' - K)) :=
    (Equiv.cast (congrArg (fun k => Fin (2 ^ k)) hKsplit)).trans (splitFinEquiv K (K' - K))
  have hSymm : ∀ p : Fin (2 ^ K) × Fin (2 ^ (K' - K)),
      bitsOfFin K' (e.symm p) = bitsOfFin K p.1 ++ bitsOfFin (K' - K) p.2 := fun p => by
    dsimp only [e]
    rw [Equiv.symm_trans_apply, bitsOfFin_equiv_cast_symm hKsplit, bitsOfFin_splitFinEquiv_symm]
  have hBitsW : ∀ w : Fin (2 ^ K'),
      bitsOfFin K' w = bitsOfFin K (e w).1 ++ bitsOfFin (K' - K) (e w).2 := fun w => by
    have h1 := hSymm (e w)
    rwa [e.symm_apply_apply] at h1
  have hCount : accCount (WordProg.precompTransKeepWit f body) m' x = accCount p m fx := by
    unfold accCount
    refine Finset.card_bij
      (fun w hw => (e w).1)
      (fun w hw => ?_)
      (fun w₁ hw₁ w₂ hw₂ heq => ?_)
      (fun u hu => ⟨e.symm (u, ⟨0, Nat.two_pow_pos _⟩), ?_, by simp⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      rw [WordProg.eval0, WordProg.eval_precompTransKeepWit f hfLen] at hw
      simp only [body, WordProg.eval, NatExpr.eval, List.drop_zero, List.take_length,
        Bool.and_eq_true] at hw
      have htk : (bitsOfFin K' w).take K = bitsOfFin K (e w).1 := by
        rw [hBitsW w, List.take_left' (bitsOfFin_length K _)]
      have h2 := hw.2
      rw [htk] at h2
      exact h2
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
      rw [WordProg.eval0, WordProg.eval_precompTransKeepWit f hfLen] at hw₁ hw₂
      simp only [body, WordProg.eval, Bool.and_eq_true] at hw₁ hw₂
      have hZero : ∀ w : Fin (2 ^ K'),
          (WordProg.witAllFalse PolyBound.idPlusOne (.poly m .inLen) (.sub .witLen (.poly m .inLen))).eval fx
            (bitsOfFin K' w) [] = true → (e w).2.val = 0 := by
        intro w hw0
        have hBnd : K' - K ≤ PolyBound.idPlusOne.eval (fx.length + K') := by
          rw [PolyBound.eval_idPlusOne]; omega
        rw [WordProg.eval_witAllFalse _ _ _ _ _ _
          (by simpa [NatExpr.eval, bitsOfFin_length, K, K'] using hBnd)] at hw0
        apply Nat.eq_of_testBit_eq
        intro j
        rw [Nat.zero_testBit]
        by_cases hj : j < K' - K
        · have h1 := hw0 j (by simpa [NatExpr.eval, bitsOfFin_length, K, K'] using hj)
          simp only [NatExpr.eval] at h1
          have hget : (bitsOfFin K' w).getD (K + j) false = (bitsOfFin (K' - K) (e w).2).getD j false := by
            rw [hBitsW w, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_append_right (by simp), bitsOfFin_length, Nat.add_sub_cancel_left]
          rw [hget, List.getD_eq_getElem?_getD, bitsOfFin_getElem? (K' - K) _ hj, Option.getD_some] at h1
          exact h1
        · exact Nat.testBit_eq_false_of_lt
            (lt_of_lt_of_le (e w).2.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
      have hz1 := hZero w₁ hw₁.1
      have hz2 := hZero w₂ hw₂.1
      apply e.injective
      apply Prod.ext heq (Fin.ext (hz1.trans hz2.symm))
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      rw [WordProg.eval0, WordProg.eval_precompTransKeepWit f hfLen]
      simp only [body, WordProg.eval, NatExpr.eval, List.drop_zero, List.take_length,
        Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · have hBnd : K' - K ≤ PolyBound.idPlusOne.eval (fx.length + K') := by
          rw [PolyBound.eval_idPlusOne]; omega
        rw [WordProg.eval_witAllFalse _ _ _ _ _ _
          (by simpa [NatExpr.eval, bitsOfFin_length, K, K'] using hBnd)]
        intro j hj
        simp only [NatExpr.eval, bitsOfFin_length] at hj ⊢
        rw [hSymm, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by rw [bitsOfFin_length]; dsimp only [K, fx]; omega),
          bitsOfFin_length, show m.eval fx.length + j - K = j by dsimp only [K]; omega,
          bitsOfFin_getElem? (K' - K) _ hj, Option.getD_some, Nat.zero_testBit]
      · have htk : (bitsOfFin K' (e.symm (u, ⟨0, Nat.two_pow_pos _⟩))).take K = bitsOfFin K u := by
          rw [hSymm, List.take_left' (bitsOfFin_length K _)]
        rw [htk]
        exact hu
  rw [hCount]
  exact hp fx

/-- Transducer projecting the first component of `pairWord x w` (`fstPairTrans.eval (pairWord x w) = x`). -/
def fstPairTrans : WordTrans where
  outBound := PolyBound.idPlusOne
  outLenExpr := .firstFalseIn (.const 0)
  outBit := .inBit (.add (.add (.firstFalseIn (.const 0)) (.const 1)) (.var 0))

/-- `fstPairTrans.eval (pairWord x w) = x`. -/
@[simp] theorem eval_fstPairTrans (x w : Word) : fstPairTrans.eval (pairWord x w) = x := by
  unfold fstPairTrans WordTrans.eval
  have hff : (NatExpr.firstFalseIn (.const 0)).eval (pairWord x w) [] [] = x.length := by
    simp [NatExpr.eval, firstFalseIdx_pairWord]
  have hle : x.length ≤ PolyBound.idPlusOne.eval (pairWord x w).length := by
    simp [PolyBound.eval_idPlusOne, pairWord_length]; omega
  have hmin : min (PolyBound.idPlusOne.eval (pairWord x w).length)
      ((NatExpr.firstFalseIn (.const 0)).eval (pairWord x w) [] []) = x.length := by
    rw [hff, Nat.min_eq_right hle]
  apply List.ext_getElem
  · rw [List.length_ofFn, hmin]
  · intro i hi1 hi2
    rw [List.getElem_ofFn]
    simp only [WordProg.eval, NatExpr.eval, List.drop_zero, firstFalseIdx_pairWord,
      List.getD_cons_zero]
    rw [getD_pairWord]
    have h1 : ¬ x.length + 1 + i < x.length := by omega
    have h2 : x.length + 1 + i ≠ x.length := by omega
    have h3 : x.length + 1 + i < 2 * x.length + 1 := by omega
    simp only [h1, h2, h3, ↓reduceIte, Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi2, Option.getD_some]

/-- Every language in `⊕P` belongs to `BP_{exp} · ⊕P` (zero error). -/
theorem inParityP_subset_bpExpParityP {L : Lang} (h : InParityP L) : BPExpOp InParityP L := by
  intro e
  refine ⟨fun z => L (fstPairTrans.eval z), PolyBound.const 0,
    inParityP_precomp_trans h fstPairTrans (fun _ _ _ => rfl), fun x => ?_⟩
  have hEmpty : (Finset.univ.filter fun w : Fin (2 ^ (PolyBound.const 0).eval x.length) =>
      L (fstPairTrans.eval (pairWord x (bitsOfFin ((PolyBound.const 0).eval x.length) w))) ≠ L x) = ∅ := by
    ext w; simp
  rw [hEmpty, Finset.card_empty, Nat.zero_mul]
  exact Nat.zero_le _

/-- `BP_{exp} · 𝒞` is closed under complementation whenever `𝒞` is. -/
theorem bpExpOp_compl_closed {𝒞 : ComplexityClass}
    (hCompl : ∀ A, 𝒞 A → 𝒞 (complLang A)) {L : Lang} (h : BPExpOp 𝒞 L) :
    BPExpOp 𝒞 (complLang L) := by
  intro e
  obtain ⟨A, m, hA, hErr⟩ := h e
  refine ⟨complLang A, m, hCompl A hA, fun x => ?_⟩
  have hEq : (Finset.univ.filter fun w : Fin (2 ^ m.eval x.length) =>
      complLang A (pairWord x (bitsOfFin (m.eval x.length) w)) ≠ complLang L x) =
      (Finset.univ.filter fun w : Fin (2 ^ m.eval x.length) =>
        A (pairWord x (bitsOfFin (m.eval x.length) w)) ≠ L x) := by
    ext w
    simp [complLang]
  rw [hEq]
  exact hErr x

/-- Exponentially small error bounded-error operator refines `BP · 𝒞` (`BP_{exp} · 𝒞 ⊆ BP · 𝒞`). -/
theorem bpExpOp_subset_bpOp {𝒞 : ComplexityClass} {L : Lang} (h : BPExpOp 𝒞 L) : BPOp 𝒞 L := by
  obtain ⟨A, m, hA, hErr⟩ := h (PolyBound.const 2)
  refine ⟨A, m, hA, fun x => ?_⟩
  have hBad := hErr x
  rw [PolyBound.eval_const] at hBad
  have hSum : (Finset.univ.filter fun w : Fin (2 ^ m.eval x.length) =>
      A (pairWord x (bitsOfFin (m.eval x.length) w)) = L x).card +
      (Finset.univ.filter fun w : Fin (2 ^ m.eval x.length) =>
        A (pairWord x (bitsOfFin (m.eval x.length) w)) ≠ L x).card =
      2 ^ m.eval x.length := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 ^ m.eval x.length))))
      (p := fun w => A (pairWord x (bitsOfFin (m.eval x.length) w)) = L x)
    simpa [Fintype.card_fin] using h1
  omega

/-! ## Section 2: Valiant–Vazirani Affine Hashing and `PH ⊆ BP_{exp} · ⊕P` -/

/-- `𝔽₂` inner product `⟨a, w⟩ mod 2` of two `M`-bit integers. -/
def dotF2 (M : Nat) (a w : Fin (2 ^ M)) : Bool :=
  decide (((List.range M).filter fun i => a.val.testBit i && w.val.testBit i).length % 2 = 1)

private def flipBitFin (M i₀ : Nat) (hi₀ : i₀ < M) (a : Fin (2 ^ M)) : Fin (2 ^ M) :=
  ⟨a.val ^^^ (1 <<< i₀), by
    have hlt : 1 <<< i₀ < 2 ^ M := by
      rw [Nat.shiftLeft_eq, Nat.one_mul]
      exact Nat.pow_lt_pow_right (by decide) hi₀
    exact Nat.xor_lt_two_pow a.isLt hlt⟩

private theorem flipBitFin_testBit (M i₀ : Nat) (hi₀ : i₀ < M) (a : Fin (2 ^ M)) (j : Nat) :
    (flipBitFin M i₀ hi₀ a).val.testBit j =
      if j = i₀ then !a.val.testBit j else a.val.testBit j := by
  simp only [flipBitFin, Nat.testBit_xor, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
  by_cases h : j = i₀
  · subst h; simp
  · simp [h, show ¬ i₀ = j by omega]

private theorem flipBitFin_involutive (M i₀ : Nat) (hi₀ : i₀ < M) (a : Fin (2 ^ M)) :
    flipBitFin M i₀ hi₀ (flipBitFin M i₀ hi₀ a) = a := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  rw [flipBitFin_testBit, flipBitFin_testBit]
  split_ifs <;> simp

private theorem filter_range_flip_one (M i₀ : Nat) (hi₀ : i₀ < M) (p q : Nat → Bool)
    (hSame : ∀ j < M, j ≠ i₀ → p j = q j) (hDiff : p i₀ = !q i₀) :
    decide (((List.range M).filter p).length % 2 = 1) =
      !decide (((List.range M).filter q).length % 2 = 1) := by
  have hDiffSum : ∀ (l : List Nat), l.Nodup → i₀ ∈ l → (∀ j ∈ l, j < M) →
      decide ((l.filter p).length % 2 = 1) = !decide ((l.filter q).length % 2 = 1) := by
    intro l hnd hmem hlt
    induction l with
    | nil => cases hmem
    | cons a t ih =>
        rw [List.nodup_cons] at hnd
        by_cases ha : a = i₀
        · subst ha
          have hrest : t.filter p = t.filter q := by
            refine List.filter_congr fun j hj => ?_
            exact hSame j (hlt j (List.mem_cons_of_mem _ hj)) (fun hEq => hnd.1 (hEq ▸ hj))
          simp only [List.filter_cons, hrest, hDiff]
          cases q a <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte, List.length_cons] <;>
            cases hmod : (t.filter q).length % 2 with
            | zero => simp [Nat.add_mod, hmod]
            | succ r =>
                have hr : r = 0 := by omega
                subst hr
                simp [Nat.add_mod, hmod]
        · have hmemT : i₀ ∈ t := by
            rcases List.mem_cons.mp hmem with rfl | ht
            · exact (ha rfl).elim
            · exact ht
          have hRec := ih hnd.2 hmemT (fun j hj => hlt j (List.mem_cons_of_mem _ hj))
          have hpa : p a = q a := hSame a (hlt a List.mem_cons_self) ha
          simp only [List.filter_cons, hpa]
          cases q a
          · exact hRec
          · simp only [↓reduceIte, List.length_cons]
            have hflip : ∀ k : Nat, decide ((k + 1) % 2 = 1) = !decide (k % 2 = 1) := by
              intro k
              cases hk : k % 2 with
              | zero => simp [Nat.add_mod, hk]
              | succ r =>
                  have hr : r = 0 := by omega
                  subst hr
                  simp [Nat.add_mod, hk]
            rw [hflip, hflip, hRec]
  exact hDiffSum (List.range M) List.nodup_range (List.mem_range.mpr hi₀)
    (fun j hj => List.mem_range.mp hj)

private theorem dotF2_flipBitFin (M i₀ : Nat) (hi₀ : i₀ < M) (a w : Fin (2 ^ M)) :
    dotF2 M (flipBitFin M i₀ hi₀ a) w =
      if w.val.testBit i₀ then !dotF2 M a w else dotF2 M a w := by
  unfold dotF2
  by_cases hw : w.val.testBit i₀ = true
  · simp only [hw, ↓reduceIte]
    refine filter_range_flip_one M i₀ hi₀ _ _ (fun j _ hne => ?_) ?_
    · rw [flipBitFin_testBit]; simp [hne]
    · rw [flipBitFin_testBit]; simp [hw]
  · simp only [hw]
    have hwF : w.val.testBit i₀ = false := by cases h : w.val.testBit i₀ <;> simp_all
    refine congrArg (fun l : List Nat => decide (l.length % 2 = 1)) ?_
    refine List.filter_congr fun j _ => ?_
    rw [flipBitFin_testBit]
    split_ifs with h
    · subst h; simp [hwF]
    · rfl

/-- Single-trial `t`-equation affine hash test over `𝔽₂^M`: `∀ j < t, ⟨a_j, w⟩ ⊕ b_j = 0`. -/
def affinePass (M t : Nat) (h : Fin t → Fin (2 ^ M) × Bool) (w : Fin (2 ^ M)) : Bool :=
  decide (∀ j : Fin t, Bool.xor (dotF2 M (h j).1 w) (h j).2 = false)

private theorem card_affinePass_single (M t : Nat) (w : Fin (2 ^ M)) :
    (Finset.univ.filter fun h : Fin t → Fin (2 ^ M) × Bool => affinePass M t h w = true).card =
      (2 ^ M) ^ t := by
  have hbij : (Finset.univ.filter fun h : Fin t → Fin (2 ^ M) × Bool =>
      affinePass M t h w = true).card = (Finset.univ : Finset (Fin t → Fin (2 ^ M))).card := by
    refine Finset.card_bij
      (fun h _ j => (h j).1)
      (fun _ _ => Finset.mem_univ _)
      (fun h₁ hh₁ h₂ hh₂ heq => ?_)
      (fun a _ => ⟨fun j => (a j, dotF2 M (a j) w), ?_, rfl⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, affinePass, decide_eq_true_eq] at hh₁ hh₂
      funext j
      have h1 : (h₁ j).1 = (h₂ j).1 := congrFun heq j
      have hb1 : (h₁ j).2 = dotF2 M (h₁ j).1 w := by
        have := hh₁ j
        cases hd : dotF2 M (h₁ j).1 w <;> cases hb : (h₁ j).2 <;> simp_all
      have hb2 : (h₂ j).2 = dotF2 M (h₂ j).1 w := by
        have := hh₂ j
        cases hd : dotF2 M (h₂ j).1 w <;> cases hb : (h₂ j).2 <;> simp_all
      exact Prod.ext h1 (by rw [hb1, hb2, h1])
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, affinePass, decide_eq_true_eq]
      intro j; cases dotF2 M (a j) w <;> rfl
  rw [hbij, Finset.card_univ, Fintype.card_pi_const, Fintype.card_fin]

private theorem card_dotF2_eq_single_row (M : Nat) {w w' : Fin (2 ^ M)} (hne : w ≠ w') :
    2 * (Finset.univ.filter fun a : Fin (2 ^ M) => dotF2 M a w = dotF2 M a w').card = 2 ^ M := by
  have hex : ∃ i₀ < M, w.val.testBit i₀ ≠ w'.val.testBit i₀ := by
    by_contra hall
    apply hne
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < M
    · by_contra hdiff
      exact hall ⟨j, hj, hdiff⟩
    · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le w.isLt (Nat.pow_le_pow_right (by decide) (by omega))),
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le w'.isLt (Nat.pow_le_pow_right (by decide) (by omega)))]
  obtain ⟨i₀, hi₀, hdiff⟩ := hex
  have hflipNeq : ∀ a : Fin (2 ^ M),
      (dotF2 M (flipBitFin M i₀ hi₀ a) w = dotF2 M (flipBitFin M i₀ hi₀ a) w') ↔
        dotF2 M a w ≠ dotF2 M a w' := by
    intro a
    rw [dotF2_flipBitFin, dotF2_flipBitFin]
    cases hw : w.val.testBit i₀ <;> cases hw' : w'.val.testBit i₀
    · exact (hdiff (hw.trans hw'.symm)).elim
    · cases dotF2 M a w <;> cases dotF2 M a w' <;> decide
    · cases dotF2 M a w <;> cases dotF2 M a w' <;> decide
    · exact (hdiff (hw.trans hw'.symm)).elim
  have hEqCard : (Finset.univ.filter fun a : Fin (2 ^ M) => dotF2 M a w = dotF2 M a w').card =
      (Finset.univ.filter fun a : Fin (2 ^ M) => dotF2 M a w ≠ dotF2 M a w').card := by
    refine Finset.card_bij (fun a _ => flipBitFin M i₀ hi₀ a)
      (fun a ha => ?_)
      (fun a₁ _ a₂ _ he => by
        have := congrArg (flipBitFin M i₀ hi₀) he
        rwa [flipBitFin_involutive, flipBitFin_involutive] at this)
      (fun a ha => ⟨flipBitFin M i₀ hi₀ a, ?_, flipBitFin_involutive M i₀ hi₀ a⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      have h1 := (hflipNeq (flipBitFin M i₀ hi₀ a)).mp
      rw [flipBitFin_involutive] at h1
      exact h1 ha
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact (hflipNeq a).mpr ha
  have hSum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 ^ M))))
    (p := fun a => dotF2 M a w = dotF2 M a w')
  rw [Finset.card_univ, Fintype.card_fin] at hSum
  have hNeqEq : (Finset.univ.filter fun a : Fin (2 ^ M) => ¬ dotF2 M a w = dotF2 M a w').card =
      (Finset.univ.filter fun a : Fin (2 ^ M) => dotF2 M a w = dotF2 M a w').card := hEqCard.symm
  omega

private theorem card_affinePass_pair (M t : Nat) {w w' : Fin (2 ^ M)} (hne : w ≠ w') :
    2 ^ t * (Finset.univ.filter fun h : Fin t → Fin (2 ^ M) × Bool =>
      affinePass M t h w = true ∧ affinePass M t h w' = true).card = (2 ^ M) ^ t := by
  let Srow : Finset (Fin (2 ^ M)) :=
    Finset.univ.filter fun a : Fin (2 ^ M) => dotF2 M a w = dotF2 M a w'
  have hbij : (Finset.univ.filter fun h : Fin t → Fin (2 ^ M) × Bool =>
      affinePass M t h w = true ∧ affinePass M t h w' = true).card =
      (Fintype.piFinset fun _ : Fin t => Srow).card := by
    refine Finset.card_bij
      (fun h _ j => (h j).1)
      (fun h hh => ?_)
      (fun h₁ hh₁ h₂ hh₂ heq => ?_)
      (fun a ha => ⟨fun j => (a j, dotF2 M (a j) w), ?_, rfl⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, affinePass, decide_eq_true_eq] at hh
      rw [Fintype.mem_piFinset]
      intro j
      simp only [Srow, Finset.mem_filter, Finset.mem_univ, true_and]
      have h1 := hh.1 j
      have h2 := hh.2 j
      cases a1 : dotF2 M (h j).1 w <;> cases a2 : dotF2 M (h j).1 w' <;> cases b0 : (h j).2 <;>
        simp [a1, a2, b0] at h1 h2 ⊢
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, affinePass, decide_eq_true_eq] at hh₁ hh₂
      funext j
      have h1 : (h₁ j).1 = (h₂ j).1 := congrFun heq j
      have hb1 : (h₁ j).2 = dotF2 M (h₁ j).1 w := by
        have := hh₁.1 j
        cases hd : dotF2 M (h₁ j).1 w <;> cases hb : (h₁ j).2 <;> simp_all
      have hb2 : (h₂ j).2 = dotF2 M (h₂ j).1 w := by
        have := hh₂.1 j
        cases hd : dotF2 M (h₂ j).1 w <;> cases hb : (h₂ j).2 <;> simp_all
      exact Prod.ext h1 (by rw [hb1, hb2, h1])
    · rw [Fintype.mem_piFinset] at ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, affinePass, decide_eq_true_eq]
      refine ⟨fun j => by cases dotF2 M (a j) w <;> rfl, fun j => ?_⟩
      have hj := ha j
      simp only [Srow, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [← hj]
      cases dotF2 M (a j) w <;> rfl
  rw [hbij, Fintype.card_piFinset_const, ← Nat.mul_pow, card_dotF2_eq_single_row M hne]

/-- **Valiant–Vazirani Isolation Lemma (exact `Nat` Bonferroni bound):**
For any nonempty witness set `S ⊆ {0, 1}^M`, at hash dimension `t = Nat.log 2 |S| + 2 ≤ M + 2`,
at least `1/8` of all affine hashes `h : 𝔽₂^M → 𝔽₂^t` isolate a unique element of `S`. -/
theorem valiant_vazirani_isolation (M : Nat) (S : Finset (Fin (2 ^ M))) (hS : 0 < S.card) :
    let t := Nat.log 2 S.card + 2
    t ≤ M + 2 ∧
    Fintype.card (Fin t → Fin (2 ^ M) × Bool) ≤
      8 * (Finset.univ.filter fun h : Fin t → Fin (2 ^ M) × Bool =>
        (S.filter fun w => affinePass M t h w = true).card = 1).card := by
  intro t
  have hsLe : S.card ≤ 2 ^ M := by
    have := S.card_le_univ; simpa [Fintype.card_fin] using this
  have hlogLe : Nat.log 2 S.card ≤ M := by
    have h1 := Nat.log_mono_right (b := 2) hsLe
    rwa [Nat.log_pow (by decide) M] at h1
  refine ⟨by omega, ?_⟩
  let H := Fintype.card (Fin t → Fin (2 ^ M) × Bool)
  have hH : H = 2 ^ t * (2 ^ M) ^ t := by
    dsimp only [H]
    rw [Fintype.card_pi_const, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      Nat.mul_pow, Nat.mul_comm]
  let X : (Fin t → Fin (2 ^ M) × Bool) → Nat :=
    fun h => (S.filter fun w => affinePass M t h w = true).card
  have hSum1 : 2 ^ t * (∑ h : Fin t → Fin (2 ^ M) × Bool, X h) = S.card * H := by
    have hswap : (∑ h : Fin t → Fin (2 ^ M) × Bool, X h) =
        ∑ w ∈ S, (Finset.univ.filter fun h : Fin t → Fin (2 ^ M) × Bool =>
          affinePass M t h w = true).card := by
      simp only [X, Finset.card_filter]
      rw [Finset.sum_comm]
    rw [hswap, Finset.mul_sum]
    have heach : ∀ w ∈ S, 2 ^ t * (Finset.univ.filter fun h : Fin t → Fin (2 ^ M) × Bool =>
        affinePass M t h w = true).card = H := fun w _ => by
      rw [card_affinePass_single M t w, hH]
    rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul]
  have hSum2 : 2 ^ (2 * t) * (∑ h : Fin t → Fin (2 ^ M) × Bool, X h * (X h - 1)) =
      S.card * (S.card - 1) * H := by
    have hpair : ∀ h : Fin t → Fin (2 ^ M) × Bool,
        X h * (X h - 1) = ∑ w ∈ S, ∑ w' ∈ S.erase w,
          if affinePass M t h w = true ∧ affinePass M t h w' = true then 1 else 0 := by
      intro h
      let A := S.filter fun w => affinePass M t h w = true
      have hA : ∑ w ∈ A, (A.erase w).card = A.card * (A.card - 1) := by
        have h1 : ∀ w ∈ A, (A.erase w).card = A.card - 1 := fun w hw => Finset.card_erase_of_mem hw
        rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]
      rw [show X h = A.card from rfl, ← hA]
      trans (∑ w ∈ S, if affinePass M t h w = true then (A.erase w).card else 0)
      · rw [Finset.sum_filter]
      · refine Finset.sum_congr rfl fun w _ => ?_
        by_cases hw : affinePass M t h w = true
        · simp only [hw, ↓reduceIte, true_and]
          have heq : A.erase w = (S.erase w).filter (fun w' => affinePass M t h w' = true) := by
            ext w'; simp [A, and_assoc]
          rw [heq, Finset.card_filter]
        · simp [hw]
    have hswap : (∑ h : Fin t → Fin (2 ^ M) × Bool, X h * (X h - 1)) =
        ∑ w ∈ S, ∑ w' ∈ S.erase w,
          (Finset.univ.filter fun h : Fin t → Fin (2 ^ M) × Bool =>
            affinePass M t h w = true ∧ affinePass M t h w' = true).card := by
      simp_rw [hpair]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w' _ => ?_
      rw [Finset.card_filter]
    rw [hswap, Finset.mul_sum]
    have hpow : 2 ^ (2 * t) = 2 ^ t * 2 ^ t := by rw [Nat.two_mul, pow_add]
    have heach : ∀ w ∈ S, 2 ^ (2 * t) * ∑ w' ∈ S.erase w,
        (Finset.univ.filter fun h : Fin t → Fin (2 ^ M) × Bool =>
          affinePass M t h w = true ∧ affinePass M t h w' = true).card =
        (S.card - 1) * H := by
      intro w hw
      rw [Finset.mul_sum]
      have hinner : ∀ w' ∈ S.erase w,
          2 ^ (2 * t) * (Finset.univ.filter fun h : Fin t → Fin (2 ^ M) × Bool =>
            affinePass M t h w = true ∧ affinePass M t h w' = true).card = H := by
        intro w' hw'
        have hne : w ≠ w' := (Finset.ne_of_mem_erase hw').symm
        rw [hpow, Nat.mul_assoc, card_affinePass_pair M t hne, hH]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hw]
    rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, Nat.mul_assoc]
  have hBonf : ∑ h : Fin t → Fin (2 ^ M) × Bool, X h ≤
      (Finset.univ.filter fun h : Fin t → Fin (2 ^ M) × Bool => X h = 1).card +
      ∑ h : Fin t → Fin (2 ^ M) × Bool, X h * (X h - 1) := by
    rw [Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun h _ => ?_
    rcases hn : X h with _ | _ | k
    · simp
    · simp
    · simp only [show k + 2 ≠ 1 by omega, ↓reduceIte, Nat.zero_add, Nat.add_sub_cancel]
      nlinarith
  have hBonfMul : 2 ^ t * (S.card * H) ≤
      2 ^ (2 * t) * (Finset.univ.filter fun h : Fin t → Fin (2 ^ M) × Bool => X h = 1).card +
      S.card * (S.card - 1) * H := by
    have hpow : 2 ^ (2 * t) = 2 ^ t * 2 ^ t := by rw [Nat.two_mul, pow_add]
    have h1 := Nat.mul_le_mul_left (2 ^ (2 * t)) hBonf
    have hDist : 2 ^ (2 * t) * ((Finset.univ.filter fun h : Fin t → Fin (2 ^ M) × Bool => X h = 1).card +
        ∑ h : Fin t → Fin (2 ^ M) × Bool, X h * (X h - 1)) =
        2 ^ (2 * t) * (Finset.univ.filter fun h : Fin t → Fin (2 ^ M) × Bool => X h = 1).card +
        2 ^ (2 * t) * (∑ h : Fin t → Fin (2 ^ M) × Bool, X h * (X h - 1)) := Nat.mul_add _ _ _
    rw [hDist, hSum2] at h1
    have hL : 2 ^ (2 * t) * ∑ h, X h = 2 ^ t * (S.card * H) := by
      rw [hpow, Nat.mul_assoc, hSum1]
    rwa [hL] at h1
  let L := 2 ^ Nat.log 2 S.card
  have hLle : L ≤ S.card := Nat.pow_log_le_self 2 (by omega)
  have hSLt : S.card < 2 * L := by
    have := Nat.lt_pow_succ_log_self (b := 2) (by decide) S.card
    simpa [L, pow_succ, Nat.mul_comm] using this
  have h2t : 2 ^ t = 4 * L := by
    change 2 ^ (Nat.log 2 S.card + 2) = 4 * 2 ^ Nat.log 2 S.card
    rw [pow_add]; ring
  have hStep : 2 ^ (2 * t) * H ≤
      8 * (2 ^ (2 * t) * (Finset.univ.filter fun h : Fin t → Fin (2 ^ M) × Bool => X h = 1).card) := by
    have hS1 : S.card * (S.card - 1) ≤ 2 * L * S.card := by
      have : S.card - 1 ≤ 2 * L := by omega
      calc S.card * (S.card - 1) ≤ S.card * (2 * L) := Nat.mul_le_mul_left _ this
        _ = 2 * L * S.card := Nat.mul_comm _ _
    have hDiff : 2 * L * S.card * H ≤
        2 ^ (2 * t) * (Finset.univ.filter fun h : Fin t → Fin (2 ^ M) × Bool => X h = 1).card := by
      have h1 : 2 ^ t * (S.card * H) = 2 * L * S.card * H + 2 * L * S.card * H := by rw [h2t]; ring
      have h2 : S.card * (S.card - 1) * H ≤ 2 * L * S.card * H := Nat.mul_le_mul_right H hS1
      omega
    have hpow2 : 2 ^ (2 * t) = 16 * L * L := by
      rw [Nat.two_mul, pow_add, h2t]; ring
    have hLH : 16 * L * L * H ≤ 16 * L * S.card * H := by
      have : 16 * L * L ≤ 16 * L * S.card := Nat.mul_le_mul_left (16 * L) hLle
      exact Nat.mul_le_mul_right H this
    calc 2 ^ (2 * t) * H = 16 * L * L * H := by rw [hpow2]
      _ ≤ 16 * L * S.card * H := hLH
      _ = 8 * (2 * L * S.card * H) := by ring
      _ ≤ 8 * (2 ^ (2 * t) * (Finset.univ.filter fun h : Fin t → Fin (2 ^ M) × Bool => X h = 1).card) :=
          Nat.mul_le_mul_left 8 hDiff
  have hMulComm : 8 * (2 ^ (2 * t) * (Finset.univ.filter fun h : Fin t → Fin (2 ^ M) × Bool =>
      X h = 1).card) =
      2 ^ (2 * t) * (8 * (Finset.univ.filter fun h : Fin t → Fin (2 ^ M) × Bool =>
        X h = 1).card) := by ring
  rw [hMulComm] at hStep
  exact Nat.le_of_mul_le_mul_left hStep (Nat.two_pow_pos (2 * t))

/-- Word-level `t`-equation affine hash predicate on a flat hash word `hW` (of length `(M+2)*(M+1)`)
and witness word `w` (of length `M`). -/
def wordAffinePass (M t : Nat) (hW w : Word) : Bool :=
  decide (∀ j < t,
    Bool.xor
      (decide (((List.range M).filter fun i =>
        hW.getD (j * (M + 1) + i) false && w.getD i false).length % 2 = 1))
      (hW.getD (j * (M + 1) + M) false) = false)

private def bitsToHashRows (M : Nat) : ∀ (t : Nat), Fin (2 ^ (t * (M + 1))) ≃ (Fin t → Fin (2 ^ M) × Bool)
  | 0 =>
      { toFun := fun _ => Fin.elim0
        invFun := fun _ => ⟨0, Nat.two_pow_pos _⟩
        left_inv := fun x => by
          apply Fin.ext; dsimp only; have hx := x.isLt; simp only [Nat.zero_mul, pow_zero] at hx; omega
        right_inv := fun f => by funext j; exact Fin.elim0 j }
  | t + 1 =>
      have hMul : (t + 1) * (M + 1) = (M + 1) + t * (M + 1) := by ring
      let eSplit : Fin (2 ^ ((t + 1) * (M + 1))) ≃
          (Fin (2 ^ M) × Bool) × (Fin t → Fin (2 ^ M) × Bool) :=
        (Equiv.cast (congrArg (fun k => Fin (2 ^ k)) hMul)).trans
          ((splitFinEquiv (M + 1) (t * (M + 1))).trans
            (Equiv.prodCongr
              ((splitFinEquiv M 1).trans (Equiv.prodCongr (Equiv.refl _)
                { toFun := fun b => decide (b.val = 1)
                  invFun := fun b => if b then ⟨1, by decide⟩ else ⟨0, by decide⟩
                  left_inv := fun b => by fin_cases b <;> rfl
                  right_inv := fun b => by cases b <;> rfl }))
              (bitsToHashRows M t)))
      eSplit.trans
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun f => (f 0, fun j => f j.succ)
          left_inv := fun ⟨_, _⟩ => by simp
          right_inv := fun f => by
            funext j
            refine Fin.cases ?_ ?_ j <;> simp }

private theorem bitsOfFin_bitsToHashRows_getD (M : Nat) :
    ∀ (t : Nat) (h : Fin t → Fin (2 ^ M) × Bool) (j : Fin t),
      (∀ i < M, (bitsOfFin (t * (M + 1)) ((bitsToHashRows M t).symm h)).getD
          (j.val * (M + 1) + i) false = (h j).1.val.testBit i) ∧
      (bitsOfFin (t * (M + 1)) ((bitsToHashRows M t).symm h)).getD
          (j.val * (M + 1) + M) false = (h j).2
  | 0, _, j => Fin.elim0 j
  | t + 1, h, j => by
      have hMul : (t + 1) * (M + 1) = (M + 1) + t * (M + 1) := by ring
      let b0 : Fin 2 := if (h 0).2 then ⟨1, by decide⟩ else ⟨0, by decide⟩
      have hbits : bitsOfFin ((t + 1) * (M + 1)) ((bitsToHashRows M (t + 1)).symm h) =
          bitsOfFin M (h 0).1 ++ bitsOfFin 1 b0 ++
            bitsOfFin (t * (M + 1)) ((bitsToHashRows M t).symm (fun k => h k.succ)) := by
        change bitsOfFin ((t + 1) * (M + 1))
          ((Equiv.cast (congrArg (fun k => Fin (2 ^ k)) hMul)).symm
            ((splitFinEquiv (M + 1) (t * (M + 1))).symm
              ((splitFinEquiv M 1).symm ((h 0).1, b0),
                (bitsToHashRows M t).symm (fun k => h k.succ)))) = _
        rw [bitsOfFin_equiv_cast_symm hMul, bitsOfFin_splitFinEquiv_symm,
          bitsOfFin_splitFinEquiv_symm]
      have hb0 : bitsOfFin 1 b0 = [(h 0).2] := by
        dsimp only [b0]; cases (h 0).2 <;> rfl
      rw [hbits, hb0]
      refine Fin.cases ?_ ?_ j
      · constructor
        · intro i hi
          simp only [Fin.val_zero, Nat.zero_mul, Nat.zero_add]
          rw [List.append_assoc, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by simp [hi]), bitsOfFin_getElem? M _ hi, Option.getD_some]
        · simp only [Fin.val_zero, Nat.zero_mul, Nat.zero_add]
          rw [List.append_assoc, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by simp), bitsOfFin_length]
          simp
      · intro k
        have ih := bitsOfFin_bitsToHashRows_getD M t (fun r => h r.succ) k
        have hlenPref : (bitsOfFin M (h 0).1 ++ [(h 0).2]).length = M + 1 := by simp
        constructor
        · intro i hi
          have hidx : k.succ.val * (M + 1) + i = (M + 1) + (k.val * (M + 1) + i) := by
            simp only [Fin.val_succ]; ring
          rw [hidx, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by rw [hlenPref]; omega), hlenPref, Nat.add_sub_cancel_left]
          exact ih.1 i hi
        · have hidx : k.succ.val * (M + 1) + M = (M + 1) + (k.val * (M + 1) + M) := by
            simp only [Fin.val_succ]; ring
          rw [hidx, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by rw [hlenPref]; omega), hlenPref, Nat.add_sub_cancel_left]
          exact ih.2

private theorem wordAffinePass_isolation_bits (M : Nat) (S : Finset (Fin (2 ^ M))) (hS : 0 < S.card) :
    let t := Nat.log 2 S.card + 2
    let Hbits := (M + 2) * (M + 1)
    t ≤ M + 2 ∧
    2 ^ Hbits ≤ 8 * (Finset.univ.filter fun h : Fin (2 ^ Hbits) =>
      (S.filter fun w => wordAffinePass M t (bitsOfFin Hbits h) (bitsOfFin M w) = true).card = 1).card := by
  intro t Hbits
  obtain ⟨htLe, hIso⟩ := valiant_vazirani_isolation M S hS
  refine ⟨htLe, ?_⟩
  let pad := (M + 2 - t) * (M + 1)
  have hSplit : Hbits = t * (M + 1) + pad := by
    dsimp only [Hbits, pad]
    have : M + 2 = t + (M + 2 - t) := by omega
    conv_lhs => rw [this]
    rw [Nat.add_mul]
  let e : Fin (2 ^ Hbits) ≃ (Fin t → Fin (2 ^ M) × Bool) × Fin (2 ^ pad) :=
    (Equiv.cast (congrArg (fun k => Fin (2 ^ k)) hSplit)).trans
      ((splitFinEquiv (t * (M + 1)) pad).trans
        (Equiv.prodCongr (bitsToHashRows M t) (Equiv.refl _)))
  have hAgree : ∀ (h : Fin t → Fin (2 ^ M) × Bool) (p : Fin (2 ^ pad)) (w : Fin (2 ^ M)),
      wordAffinePass M t (bitsOfFin Hbits (e.symm (h, p))) (bitsOfFin M w) = affinePass M t h w := by
    intro h p w
    have hbits : bitsOfFin Hbits (e.symm (h, p)) =
        bitsOfFin (t * (M + 1)) ((bitsToHashRows M t).symm h) ++ bitsOfFin pad p := by
      dsimp only [e]
      rw [Equiv.symm_trans_apply, Equiv.symm_trans_apply, Equiv.prodCongr_symm]
      simp only [Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.coe_refl, Prod.map_apply, id_eq]
      rw [bitsOfFin_equiv_cast_symm hSplit, bitsOfFin_splitFinEquiv_symm]
    rw [Bool.eq_iff_iff, wordAffinePass, affinePass, decide_eq_true_eq, decide_eq_true_eq]
    constructor
    · intro hall j
      have h1 := hall j.val j.isLt
      have hrow := bitsOfFin_bitsToHashRows_getD M t h j
      have hDot : ((List.range M).filter fun i =>
          (bitsOfFin Hbits (e.symm (h, p))).getD (j.val * (M + 1) + i) false &&
            (bitsOfFin M w).getD i false) =
          ((List.range M).filter fun i => (h j).1.val.testBit i && w.val.testBit i) := by
        refine List.filter_congr fun i hi => ?_
        have hiM : i < M := List.mem_range.mp hi
        have hlt : j.val * (M + 1) + i < t * (M + 1) := by
          have : (j.val + 1) * (M + 1) ≤ t * (M + 1) := Nat.mul_le_mul_right _ j.isLt
          linarith
        rw [hbits, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by simp [hlt]), ← List.getD_eq_getElem?_getD, hrow.1 i hiM,
          List.getD_eq_getElem?_getD, bitsOfFin_getElem? M w hiM, Option.getD_some]
      have hB : (bitsOfFin Hbits (e.symm (h, p))).getD (j.val * (M + 1) + M) false = (h j).2 := by
        have hlt : j.val * (M + 1) + M < t * (M + 1) := by
          have : (j.val + 1) * (M + 1) ≤ t * (M + 1) := Nat.mul_le_mul_right _ j.isLt
          linarith
        rw [hbits, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by simp [hlt]), ← List.getD_eq_getElem?_getD, hrow.2]
      rw [hDot, hB] at h1
      exact h1
    · intro hall j hj
      have hrow := bitsOfFin_bitsToHashRows_getD M t h ⟨j, hj⟩
      have hDot : ((List.range M).filter fun i =>
          (bitsOfFin Hbits (e.symm (h, p))).getD (j * (M + 1) + i) false &&
            (bitsOfFin M w).getD i false) =
          ((List.range M).filter fun i => (h ⟨j, hj⟩).1.val.testBit i && w.val.testBit i) := by
        refine List.filter_congr fun i hi => ?_
        have hiM : i < M := List.mem_range.mp hi
        have hlt : j * (M + 1) + i < t * (M + 1) := by
          have : (j + 1) * (M + 1) ≤ t * (M + 1) := Nat.mul_le_mul_right _ hj
          linarith
        rw [hbits, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by simp [hlt]), ← List.getD_eq_getElem?_getD, hrow.1 i hiM,
          List.getD_eq_getElem?_getD, bitsOfFin_getElem? M w hiM, Option.getD_some]
      have hB : (bitsOfFin Hbits (e.symm (h, p))).getD (j * (M + 1) + M) false = (h ⟨j, hj⟩).2 := by
        have hlt : j * (M + 1) + M < t * (M + 1) := by
          have : (j + 1) * (M + 1) ≤ t * (M + 1) := Nat.mul_le_mul_right _ hj
          linarith
        rw [hbits, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by simp [hlt]), ← List.getD_eq_getElem?_getD, hrow.2]
      rw [hDot, hB]
      exact hall ⟨j, hj⟩
  have hCardEq : (Finset.univ.filter fun h : Fin (2 ^ Hbits) =>
      (S.filter fun w => wordAffinePass M t (bitsOfFin Hbits h) (bitsOfFin M w) = true).card = 1).card =
      (Finset.univ.filter fun h : Fin t → Fin (2 ^ M) × Bool =>
        (S.filter fun w => affinePass M t h w = true).card = 1).card * 2 ^ pad := by
    have h1 : (Finset.univ.filter fun h : Fin (2 ^ Hbits) =>
        (S.filter fun w => wordAffinePass M t (bitsOfFin Hbits h) (bitsOfFin M w) = true).card = 1).card =
        (Finset.univ.filter fun q : (Fin t → Fin (2 ^ M) × Bool) × Fin (2 ^ pad) =>
          (S.filter fun w => affinePass M t q.1 w = true).card = 1).card := by
      refine Finset.card_bij (fun h _ => e h) (fun h hh => ?_) (fun _ _ _ _ he => e.injective he)
        (fun q hq => ⟨e.symm q, ?_, e.apply_symm_apply q⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
        have hback : ∀ w : Fin (2 ^ M),
            wordAffinePass M t (bitsOfFin Hbits h) (bitsOfFin M w) = affinePass M t (e h).1 w := by
          intro w
          have h1 := hAgree (e h).1 (e h).2 w
          rwa [Prod.mk.eta, e.symm_apply_apply] at h1
        simpa [hback] using hh
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        simpa [hAgree] using hq
    rw [h1, Finset.card_filter, Fintype.sum_prod_type]
    have hconst : ∀ h : Fin t → Fin (2 ^ M) × Bool,
        (∑ _ : Fin (2 ^ pad), if (S.filter fun w => affinePass M t h w = true).card = 1 then 1 else 0) =
        (if (S.filter fun w => affinePass M t h w = true).card = 1 then 1 else 0) * 2 ^ pad := by
      intro h; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm]
    simp_rw [hconst, ← Finset.sum_mul, ← Finset.card_filter]
  have hHcard : 2 ^ Hbits = Fintype.card (Fin t → Fin (2 ^ M) × Bool) * 2 ^ pad := by
    rw [← Fintype.card_fin (2 ^ Hbits), Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin]
  rw [hCardEq, hHcard, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right (2 ^ pad) hIso

private theorem card_filter_blocks_prod (B : Nat) :
    ∀ (T : Nat) (P : Fin T → Word → Bool),
      (Finset.univ.filter fun w : Fin (2 ^ (T * B)) =>
        ∀ q : Fin T, P q (((bitsOfFin (T * B) w).drop (q.val * B)).take B) = true).card =
      ∏ q : Fin T, (Finset.univ.filter fun u : Fin (2 ^ B) => P q (bitsOfFin B u) = true).card
  | 0, P => by
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
      have hEq : (Finset.univ.filter fun w : Fin (2 ^ (0 * B)) =>
          ∀ q : Fin 0, P q (((bitsOfFin (0 * B) w).drop (q.val * B)).take B) = true) =
          Finset.univ := by
        ext w; simp
      rw [hEq, Finset.card_univ, Fintype.card_fin, Nat.zero_mul, pow_zero]
  | T + 1, P => by
      have hMul : (T + 1) * B = B + T * B := by ring
      let e : Fin (2 ^ ((T + 1) * B)) ≃ Fin (2 ^ B) × Fin (2 ^ (T * B)) :=
        (Equiv.cast (congrArg (fun k => Fin (2 ^ k)) hMul)).trans (splitFinEquiv B (T * B))
      have hSplit : ∀ (u : Fin (2 ^ B)) (v : Fin (2 ^ (T * B))),
          (∀ q : Fin (T + 1), P q (((bitsOfFin ((T + 1) * B) (e.symm (u, v))).drop (q.val * B)).take B) = true) ↔
            (P 0 (bitsOfFin B u) = true ∧
             ∀ q : Fin T, P q.succ (((bitsOfFin (T * B) v).drop (q.val * B)).take B) = true) := by
        intro u v
        have hbits : bitsOfFin ((T + 1) * B) (e.symm (u, v)) = bitsOfFin B u ++ bitsOfFin (T * B) v := by
          dsimp only [e]
          rw [Equiv.symm_trans_apply, bitsOfFin_equiv_cast_symm hMul, bitsOfFin_splitFinEquiv_symm]
        rw [hbits]
        constructor
        · intro hall
          refine ⟨?_, fun q => ?_⟩
          · have h0 := hall 0
            simpa [List.take_left' (bitsOfFin_length B u)] using h0
          · have hq := hall q.succ
            have hidx : q.succ.val * B = B + q.val * B := by simp only [Fin.val_succ]; ring
            rw [hidx, ← List.drop_drop, List.drop_left' (bitsOfFin_length B u)] at hq
            exact hq
        · rintro ⟨h0, hrest⟩ q
          refine Fin.cases ?_ ?_ q
          · simpa [List.take_left' (bitsOfFin_length B u)] using h0
          · intro r
            have hidx : r.succ.val * B = B + r.val * B := by simp only [Fin.val_succ]; ring
            rw [hidx, ← List.drop_drop, List.drop_left' (bitsOfFin_length B u)]
            exact hrest r
      have hbij : (Finset.univ.filter fun w : Fin (2 ^ ((T + 1) * B)) =>
          ∀ q : Fin (T + 1), P q (((bitsOfFin ((T + 1) * B) w).drop (q.val * B)).take B) = true).card =
          (Finset.univ.filter fun u : Fin (2 ^ B) => P 0 (bitsOfFin B u) = true).card *
          (Finset.univ.filter fun v : Fin (2 ^ (T * B)) =>
            ∀ q : Fin T, P q.succ (((bitsOfFin (T * B) v).drop (q.val * B)).take B) = true).card := by
        rw [← Finset.card_product]
        refine Finset.card_bij (fun w _ => e w) (fun w hw => ?_) (fun _ _ _ _ he => e.injective he)
          (fun p hp => ⟨e.symm p, ?_, e.apply_symm_apply p⟩)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hw ⊢
          have hback : bitsOfFin ((T + 1) * B) w = bitsOfFin ((T + 1) * B) (e.symm (e w)) := by
            rw [e.symm_apply_apply]
          rw [hback] at hw
          exact (hSplit (e w).1 (e w).2).mp hw
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hp ⊢
          exact (hSplit p.1 p.2).mpr hp
      rw [hbij, card_filter_blocks_prod B T (fun q => P q.succ), Fin.prod_univ_succ]

private theorem card_filter_subwindow (off len tot : Nat) (hRange : off + len ≤ tot)
    (Q : Word → Bool) :
    (Finset.univ.filter fun r : Fin (2 ^ tot) =>
      Q (((bitsOfFin tot r).drop off).take len) = true).card * 2 ^ len =
    (Finset.univ.filter fun u : Fin (2 ^ len) => Q (bitsOfFin len u) = true).card * 2 ^ tot := by
  let tail := tot - (off + len)
  have htot : tot = off + (len + tail) := by omega
  let e : Fin (2 ^ tot) ≃ Fin (2 ^ off) × (Fin (2 ^ len) × Fin (2 ^ tail)) :=
    (Equiv.cast (congrArg (fun k => Fin (2 ^ k)) htot)).trans
      ((splitFinEquiv off (len + tail)).trans
        (Equiv.prodCongr (Equiv.refl _) (splitFinEquiv len tail)))
  have hbits : ∀ (a : Fin (2 ^ off)) (u : Fin (2 ^ len)) (b : Fin (2 ^ tail)),
      ((bitsOfFin tot (e.symm (a, (u, b)))).drop off).take len = bitsOfFin len u := by
    intro a u b
    have h1 : bitsOfFin tot (e.symm (a, (u, b))) =
        bitsOfFin off a ++ (bitsOfFin len u ++ bitsOfFin tail b) := by
      dsimp only [e]
      rw [Equiv.symm_trans_apply, Equiv.symm_trans_apply, Equiv.prodCongr_symm]
      simp only [Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.coe_refl, Prod.map_apply, id_eq]
      rw [bitsOfFin_equiv_cast_symm htot, bitsOfFin_splitFinEquiv_symm, bitsOfFin_splitFinEquiv_symm]
    rw [h1, List.drop_left' (bitsOfFin_length off a), List.take_left' (bitsOfFin_length len u)]
  have hcard : (Finset.univ.filter fun r : Fin (2 ^ tot) =>
      Q (((bitsOfFin tot r).drop off).take len) = true).card =
      2 ^ off * (Finset.univ.filter fun u : Fin (2 ^ len) => Q (bitsOfFin len u) = true).card *
        2 ^ tail := by
    have hbij : (Finset.univ.filter fun r : Fin (2 ^ tot) =>
        Q (((bitsOfFin tot r).drop off).take len) = true).card =
        (Finset.univ.filter fun p : Fin (2 ^ off) × (Fin (2 ^ len) × Fin (2 ^ tail)) =>
          Q (bitsOfFin len p.2.1) = true).card := by
      refine Finset.card_bij (fun r _ => e r) (fun r hr => ?_) (fun _ _ _ _ he => e.injective he)
        (fun p hp => ⟨e.symm p, ?_, e.apply_symm_apply p⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        have hb : bitsOfFin tot r = bitsOfFin tot (e.symm (e r)) := by rw [e.symm_apply_apply]
        rw [hb, hbits] at hr; exact hr
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        rw [hbits]; exact hp
    rw [hbij, Finset.card_filter, Fintype.sum_prod_type]
    have hinner : ∀ a : Fin (2 ^ off),
        (∑ q : Fin (2 ^ len) × Fin (2 ^ tail), if Q (bitsOfFin len q.1) = true then 1 else 0) =
        (Finset.univ.filter fun u : Fin (2 ^ len) => Q (bitsOfFin len u) = true).card * 2 ^ tail := by
      intro _
      rw [Fintype.sum_prod_type]
      have hconst : ∀ u : Fin (2 ^ len),
          (∑ _ : Fin (2 ^ tail), if Q (bitsOfFin len u) = true then 1 else 0) =
          (if Q (bitsOfFin len u) = true then 1 else 0) * 2 ^ tail := fun u => by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm]
      rw [Finset.sum_congr rfl fun u _ => hconst u, ← Finset.sum_mul, ← Finset.card_filter]
    rw [Finset.sum_congr rfl fun a _ => hinner a]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_assoc]
  rw [hcard]
  have hpow : 2 ^ tot = 2 ^ off * 2 ^ len * 2 ^ tail := by
    rw [htot, pow_add, pow_add, Nat.mul_assoc]
  rw [hpow]; ring

private theorem two_mul_seven_pow_six_le : ∀ e : Nat, 2 ^ e * 7 ^ (6 * e) ≤ 8 ^ (6 * e) := by
  intro e
  rw [pow_mul, pow_mul, ← Nat.mul_pow]
  exact Nat.pow_le_pow_left (by decide) e

/-- **Valiant–Vazirani Operator Collapse (`∃ · ⊕P ⊆ BP_{exp} · ⊕P`):**
Given any `L ∈ ∃ · ⊕P` and polynomial error exponent `e`, pairwise-independent affine hashing across
all dimensions `t ∈ {0, ..., m(|x|) + 2}` with `6 * e(|x|)` independent trials per dimension and
polynomial-length witness-product OR `1 + ∏_{q < T} (1 + #acc_q)` places `L ∈ BP_{exp} · ⊕P`. -/
theorem existsOp_inParityP_subset_bpExpParityP {L : Lang} (h : ExistsOp InParityP L) :
    BPExpOp InParityP L := by
  obtain ⟨A, m, ⟨pA, mA, hpA⟩, hL⟩ := h
  intro e
  let e1 : PolyBound := e.atLeastOne
  let K_bnd : PolyBound := (PolyBound.const 6).mul e1
  let T_bnd : PolyBound := (m.add (PolyBound.const 3)).mul K_bnd
  let H_bnd : PolyBound := (m.add (PolyBound.const 2)).mul (m.add (PolyBound.const 1))
  let R_bnd : PolyBound := T_bnd.mul H_bnd
  let pairLenBnd : PolyBound := (PolyBound.mk 2 1).add m
  let U_bnd : PolyBound := mA.comp pairLenBnd
  let blkBnd : PolyBound := (PolyBound.const 1).add (m.add U_bnd)
  let mB : PolyBound := (PolyBound.const 1).add (T_bnd.mul blkBnd)
  -- NatExprs evaluated on `in = pairWord x r` (where `n = x.length = firstFalseIn 0`).
  let nE : NatExpr := .firstFalseIn (.const 0)
  let mE : NatExpr := .poly m nE
  let kE : NatExpr := .mul (.const 6) (.poly e1 nE)
  let tE : NatExpr := .mul (.add mE (.const 3)) kE
  let hE : NatExpr := .mul (.add mE (.const 2)) (.add mE (.const 1))
  let uE : NatExpr := .poly mA (.add (.mul (.const 2) nE) (.add (.const 1) mE))
  let blkE : NatExpr := .add (.const 1) (.add mE uE)
  let totE : NatExpr := .add (.const 1) (.mul tE blkE)
  -- Build `pairWord x w_q` and evaluate `pA` on `(pairWord x w_q, u_q)` where `in = pairWord x r`,
  -- `wit = wBig`, `env = q :: _`, `blkOff = 1 + q * blkE`.
  let blkOff1 : NatExpr := .add (.const 1) (.mul (.var 0) blkE)
  let runPA : WordProg :=
    .buildWit (((PolyBound.mk 4 1).add (m.mul (PolyBound.const 2))).add U_bnd)
      (.add (.mul (.const 2) (.add (.mul (.const 2) nE) (.add (.const 1) mE)))
        (.add (.const 1) uE))
      -- Pack `pairWord (pairWord x w_q) u_q` as new witness, then swap & unpack!
      (.letNat (.add (.mul (.const 2) nE) (.add (.const 1) mE))
        (.ite (.neg (.le (.var 0) (.var 1)))
          (.const true)
          (.ite (.eq (.var 1) (.var 0))
            (.const false)
            (.ite (.neg (.le (.add (.mul (.const 2) (.var 0)) (.const 1)) (.var 1)))
              -- Bit `k = var 1 - (var 0 + 1)` of `pairWord x w_q`:
              (.letNat (.sub (.var 1) (.add (.var 0) (.const 1)))
                (.ite (.neg (.le nE (.var 0)))
                  (.const true)
                  (.ite (.eq (.var 0) nE)
                    (.const false)
                    (.ite (.neg (.le (.add (.mul (.const 2) nE) (.const 1)) (.var 0)))
                      (.inBit (.add (.add nE (.const 1)) (.sub (.var 0) (.add nE (.const 1)))))
                      (.witBit (.add (.add (.const 1) (.mul (.var 3) blkE))
                        (.add (.const 1) (.sub (.var 0) (.add (.mul (.const 2) nE) (.const 1))))))))))
              -- Bit `k = var 1 - (2 * var 0 + 1)` of `u_q`:
              (.witBit (.add (.add (.const 1) (.mul (.var 2) blkE))
                (.add (.add (.const 1) mE)
                  (.sub (.var 1) (.add (.mul (.const 2) (.var 0)) (.const 1))))))))))
      (.swapWords (.subSlice (.const 0) .inLen (.const 0) (.const 0)
        (.withEnv0 (.unpackPairInClean pA))))
  -- Check `wordAffinePass M (q / K) h_q w_q` on `(in = pairWord x r, wit = wBig, env = q :: _)`:
  let checkHash : WordProg :=
    WordProg.allRange (m.add (PolyBound.const 2)) (.div (.var 0) kE)
      -- env = j :: q :: _
      (.neg (.xor
        (WordProg.parityRange m
          -- env = i :: j :: q :: _
          (.conj (.neg (.le mE (.var 0)))
            (.conj
              (.inBit (.add (.add (.add (.mul (.const 2) nE) (.const 1)) (.mul (.var 2) hE))
                (.add (.mul (.var 1) (.add mE (.const 1))) (.var 0))))
              (.witBit (.add (.add (.const 1) (.mul (.var 2) blkE))
                (.add (.const 1) (.var 0)))))))
        (.inBit (.add (.add (.add (.mul (.const 2) nE) (.const 1)) (.mul (.var 1) hE))
          (.add (.mul (.var 0) (.add mE (.const 1))) mE)))))
  -- Check single block `q < T` (`env = q :: _`):
  let checkBlock : WordProg :=
    .ite (.witBit blkOff1)
      (WordProg.witAllFalse (m.add U_bnd) (.add blkOff1 (.const 1)) (.add mE uE))
      (.conj checkHash runPA)
  -- Top-level `⊕P` verifier `pB` on `(y = pairWord x r, wBig)`:
  let pB : WordProg :=
    .conj
      (WordProg.witAllFalse mB totE (.sub .witLen totE))
      (.ite (.witBit (.const 0))
        (WordProg.witAllFalse mB (.const 1) (.mul tE blkE))
        (WordProg.allRange T_bnd tE checkBlock))
  let B : Lang := fun y => decide (accCount pB mB y % 2 = 1)
  have hBin : InParityP B := ⟨pB, mB, fun y => by simp [B]⟩
  refine ⟨B, R_bnd, hBin, fun x => ?_⟩
  let n := x.length
  let M := m.eval n
  let E1 := e1.eval n
  let K := 6 * E1
  let T := (M + 3) * K
  let Hbits := (M + 2) * (M + 1)
  let R := R_bnd.eval n
  let U := mA.eval (2 * n + 1 + M)
  let Blk := 1 + (M + U)
  let Tot := 1 + T * Blk
  have hKle : K ≤ K_bnd.eval n := by
    dsimp only [K, K_bnd, E1]
    rw [PolyBound.eval_mul_eq, PolyBound.eval_const]
  have hTle : T ≤ T_bnd.eval n := by
    dsimp only [T, T_bnd, M]
    rw [PolyBound.eval_mul_eq]
    have h1 := PolyBound.eval_add_ge m (PolyBound.const 3) n
    rw [PolyBound.eval_const] at h1
    exact Nat.mul_le_mul h1 hKle
  have hHle : Hbits ≤ H_bnd.eval n := by
    dsimp only [Hbits, H_bnd, M]
    rw [PolyBound.eval_mul_eq]
    have h1 := PolyBound.eval_add_ge m (PolyBound.const 2) n
    have h2 := PolyBound.eval_add_ge m (PolyBound.const 1) n
    rw [PolyBound.eval_const] at h1 h2
    exact Nat.mul_le_mul h1 h2
  have hRge : T * Hbits ≤ R := by
    dsimp only [R, R_bnd]
    rw [PolyBound.eval_mul_eq]
    exact Nat.mul_le_mul hTle hHle
  have hUle : U ≤ U_bnd.eval n := by
    dsimp only [U, U_bnd]
    have h1 : 2 * n + 1 + M ≤ pairLenBnd.eval n := by
      have h2 := PolyBound.eval_add_ge (PolyBound.mk 2 1) m n
      have h21 : (PolyBound.mk 2 1).eval n = 2 * (n + 1) := by simp [PolyBound.eval]
      dsimp only [pairLenBnd, M] at h2 ⊢; omega
    exact le_trans (mA.eval_mono h1) (mA.eval_comp_ge pairLenBnd n)
  have hBlkle : Blk ≤ blkBnd.eval n := by
    have h1 := PolyBound.eval_add_ge (PolyBound.const 1) (m.add U_bnd) n
    have h2 := PolyBound.eval_add_ge m U_bnd n
    rw [PolyBound.eval_const] at h1
    dsimp only [Blk, blkBnd, M] at h1 h2 ⊢; omega
  have hTotLe : ∀ r : Word, Tot ≤ mB.eval (pairWord x r).length := by
    intro r
    have h1 : Tot ≤ mB.eval n := by
      have h2 := PolyBound.eval_add_ge (PolyBound.const 1) (T_bnd.mul blkBnd) n
      rw [PolyBound.eval_const, PolyBound.eval_mul_eq] at h2
      have h3 : T * Blk ≤ T_bnd.eval n * blkBnd.eval n := Nat.mul_le_mul hTle hBlkle
      dsimp only [Tot, mB] at h2 ⊢; omega
    exact le_trans h1 (mB.eval_mono (by simp [pairWord_length, n]; omega))
  -- For any `r` of length `R`, characterize `accCount pB mB (pairWord x r)` as `1 + ∏ q, (1 + #acc_q)`.
  let accQ (r : Word) (q : Fin T) : Nat :=
    (Finset.univ.filter fun wu : Fin (2 ^ M) × Fin (2 ^ U) =>
      wordAffinePass M (q.val / K) ((r.drop (q.val * Hbits)).take Hbits) (bitsOfFin M wu.1) = true ∧
      pA.eval0 (pairWord x (bitsOfFin M wu.1)) (bitsOfFin U wu.2) = true).card
  have hBacc : ∀ (r : Fin (2 ^ R)),
      accCount pB mB (pairWord x (bitsOfFin R r)) =
        1 + ∏ q : Fin T, (1 + accQ (bitsOfFin R r) q) := by
    intro r
    let rW := bitsOfFin R r
    let y := pairWord x rW
    let W := mB.eval y.length
    have hTotW : Tot ≤ W := hTotLe rW
    have hffY : firstFalseIdx y = n := firstFalseIdx_pairWord x rW
    have hnEval : ∀ (w : Word) (env : List Nat), nE.eval y w env = n := fun _ _ => by
      simp [nE, NatExpr.eval, hffY]
    have hMEval : ∀ (w : Word) (env : List Nat), mE.eval y w env = M := fun _ _ => by
      simp [mE, NatExpr.eval, hnEval, M]
    have hKEval : ∀ (w : Word) (env : List Nat), kE.eval y w env = K := fun _ _ => by
      simp [kE, NatExpr.eval, hnEval, K, E1]
    have hTEval : ∀ (w : Word) (env : List Nat), tE.eval y w env = T := fun _ _ => by
      simp [tE, NatExpr.eval, hMEval, hKEval, T]
    have hHEval : ∀ (w : Word) (env : List Nat), hE.eval y w env = Hbits := fun _ _ => by
      simp [hE, NatExpr.eval, hMEval, Hbits]
    have hUEval : ∀ (w : Word) (env : List Nat), uE.eval y w env = U := fun _ _ => by
      simp only [uE, NatExpr.eval, hnEval, hMEval, U]
      congr 1; omega
    have hBlkEval : ∀ (w : Word) (env : List Nat), blkE.eval y w env = Blk := fun _ _ => by
      simp [blkE, NatExpr.eval, hMEval, hUEval, Blk]
    have hTotEval : ∀ (w : Word) (env : List Nat), totE.eval y w env = Tot := fun _ _ => by
      simp [totE, NatExpr.eval, hTEval, hBlkEval, Tot]
    have hYlen : y.length = 2 * n + 1 + R := by simp [y, pairWord_length, n, rW]
    have hny : n ≤ y.length := by omega
    have hEvalBlock : ∀ (wBig : Word) (q : Fin T), wBig.length = W →
        checkBlock.eval y wBig [q.val] =
          let blk := (wBig.drop (1 + q.val * Blk)).take Blk
          if blk.getD 0 false then
            decide (∀ t < M + U, blk.getD (1 + t) false = false)
          else
            wordAffinePass M (q.val / K) ((rW.drop (q.val * Hbits)).take Hbits)
              ((blk.drop 1).take M) &&
            pA.eval0 (pairWord x ((blk.drop 1).take M)) ((blk.drop (1 + M)).take U) := by
      intro wBig q hwLen
      let blk := (wBig.drop (1 + q.val * Blk)).take Blk
      have hqRange : 1 + q.val * Blk + Blk ≤ W := by
        have h1 : (q.val + 1) * Blk ≤ T * Blk := Nat.mul_le_mul_right Blk q.isLt
        have h2 : 1 + (q.val + 1) * Blk ≤ Tot := by dsimp only [Tot]; omega
        have h3 : (q.val + 1) * Blk = q.val * Blk + Blk := Nat.succ_mul q.val Blk
        omega
      have hBlkGet : ∀ t < Blk, blk.getD t false = wBig.getD (1 + q.val * Blk + t) false := by
        intro t ht
        simp only [blk, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt ht, List.getElem?_drop]
      have hB0 : wBig.getD (1 + q.val * Blk) false = blk.getD 0 false := by
        have h := hBlkGet 0 (by dsimp only [Blk]; omega)
        simpa using h.symm
      simp only [checkBlock, WordProg.eval, blkOff1, NatExpr.eval, List.getD_cons_zero, hBlkEval, hB0]
      split_ifs with hb0
      · rw [Bool.eq_iff_iff, WordProg.eval_witAllFalse _ _ _ _ _ _ (by
          simp only [NatExpr.eval, hMEval, hUEval]
          have h1 := PolyBound.eval_add_ge m U_bnd (y.length + wBig.length)
          have h2 : M ≤ m.eval (y.length + wBig.length) := m.eval_mono (by omega)
          have h3 : U ≤ U_bnd.eval (y.length + wBig.length) := le_trans hUle (U_bnd.eval_mono (by omega))
          omega), decide_eq_true_eq]
        simp only [NatExpr.eval, List.getD_cons_zero, hBlkEval, hMEval, hUEval]
        constructor <;> intro hall t ht
        · rw [hBlkGet (1 + t) (by dsimp only [Blk]; omega)]
          have h := hall t ht
          simpa [Nat.add_assoc] using h
        · have h := hall t ht
          rw [hBlkGet (1 + t) (by dsimp only [Blk]; omega)] at h
          simpa [Nat.add_assoc] using h
      · congr 1
        · -- `checkHash` matches `wordAffinePass`
          have hqDivLe : q.val / K < M + 3 := by
            have hKpos : 0 < K := by dsimp only [K, E1, e1]; have := e.eval_atLeastOne_pos n; omega
            rw [Nat.div_lt_iff_lt_mul hKpos]
            exact q.isLt
          have hqDivBnd : q.val / K ≤ (m.add (PolyBound.const 2)).eval (y.length + wBig.length) := by
            have h1 := PolyBound.eval_add_ge m (PolyBound.const 2) (y.length + wBig.length)
            rw [PolyBound.eval_const] at h1
            have h2 : M ≤ m.eval (y.length + wBig.length) := m.eval_mono (by omega)
            -- Note: `q / K ≤ M + 2`!
            omega
          rw [Bool.eq_iff_iff, WordProg.eval_allRange, wordAffinePass, decide_eq_true_eq]
          simp only [NatExpr.eval, List.getD_cons_zero, hKEval]
          have hRowEq : ∀ j < q.val / K,
              (WordProg.neg (.xor
                (WordProg.parityRange m
                  (.conj (.neg (.le mE (.var 0)))
                    (.conj
                      (.inBit (.add (.add (.add (.mul (.const 2) nE) (.const 1)) (.mul (.var 2) hE))
                        (.add (.mul (.var 1) (.add mE (.const 1))) (.var 0))))
                      (.witBit (.add (.add (.const 1) (.mul (.var 2) blkE))
                        (.add (.const 1) (.var 0)))))))
                (.inBit (.add (.add (.add (.mul (.const 2) nE) (.const 1)) (.mul (.var 1) hE))
                  (.add (.mul (.var 0) (.add mE (.const 1))) mE))))).eval y wBig [j, q.val] = true ↔
              Bool.xor
                (decide (((List.range M).filter fun i =>
                  ((rW.drop (q.val * Hbits)).take Hbits).getD (j * (M + 1) + i) false &&
                  ((blk.drop 1).take M).getD i false).length % 2 = 1))
                (((rW.drop (q.val * Hbits)).take Hbits).getD (j * (M + 1) + M) false) = false := by
            intro j hj
            change (!(Bool.xor
              (decide (((List.range (m.eval (y.length + wBig.length))).filter fun i =>
                (WordProg.conj (.neg (.le mE (.var 0)))
                  (.conj
                    (.inBit (.add (.add (.add (.mul (.const 2) nE) (.const 1)) (.mul (.var 2) hE))
                      (.add (.mul (.var 1) (.add mE (.const 1))) (.var 0))))
                    (.witBit (.add (.add (.const 1) (.mul (.var 2) blkE))
                      (.add (.const 1) (.var 0)))))).eval y wBig [i, j, q.val]).length % 2 = 1))
              (y.getD ((NatExpr.add (.add (.add (.mul (.const 2) nE) (.const 1)) (.mul (.var 1) hE))
                (.add (.mul (.var 0) (.add mE (.const 1))) mE)).eval y wBig [j, q.val]) false))) = true ↔ _
            rw [Bool.not_eq_true']
            have hMle : M ≤ m.eval (y.length + wBig.length) := m.eval_mono (by omega)
            have hjLe : j < M + 2 := by omega
            have hFilterEq : ((List.range (m.eval (y.length + wBig.length))).filter fun i =>
                (WordProg.conj (.neg (.le mE (.var 0)))
                  (.conj
                    (.inBit (.add (.add (.add (.mul (.const 2) nE) (.const 1)) (.mul (.var 2) hE))
                      (.add (.mul (.var 1) (.add mE (.const 1))) (.var 0))))
                    (.witBit (.add (.add (.const 1) (.mul (.var 2) blkE))
                      (.add (.const 1) (.var 0)))))).eval y wBig [i, j, q.val]) =
                ((List.range M).filter fun i =>
                  ((rW.drop (q.val * Hbits)).take Hbits).getD (j * (M + 1) + i) false &&
                  ((blk.drop 1).take M).getD i false) := by
              have hsp : List.range (m.eval (y.length + wBig.length)) =
                  List.range M ++ (List.range (m.eval (y.length + wBig.length))).drop M := by
                have htake : List.range M =
                    (List.range (m.eval (y.length + wBig.length))).take M := by
                  rw [List.take_range, Nat.min_eq_left hMle]
                rw [htake, List.take_append_drop]
              rw [hsp, List.filter_append]
              have hnil : ((List.range (m.eval (y.length + wBig.length))).drop M).filter (fun i =>
                  (WordProg.conj (.neg (.le mE (.var 0)))
                    (.conj
                      (.inBit (.add (.add (.add (.mul (.const 2) nE) (.const 1)) (.mul (.var 2) hE))
                        (.add (.mul (.var 1) (.add mE (.const 1))) (.var 0))))
                      (.witBit (.add (.add (.const 1) (.mul (.var 2) blkE))
                        (.add (.const 1) (.var 0)))))).eval y wBig [i, j, q.val]) = [] := by
                rw [List.filter_eq_nil_iff]
                intro i hi
                obtain ⟨t, ht, hget⟩ := List.mem_iff_getElem.mp hi
                rw [List.getElem_drop, List.getElem_range] at hget
                simp [WordProg.eval, NatExpr.eval, hMEval, show M ≤ i by omega]
              rw [hnil, List.append_nil]
              refine List.filter_congr fun i hi => ?_
              have hiM : i < M := List.mem_range.mp hi
              simp only [WordProg.eval, NatExpr.eval, List.getD_cons_zero, List.getD_cons_succ,
                hnEval, hMEval, hHEval, hBlkEval, show ¬ M ≤ i by omega, decide_false,
                Bool.not_false, Bool.true_and]
              have hInBit : y.getD (2 * n + 1 + q.val * Hbits + (j * (M + 1) + i)) false =
                  ((rW.drop (q.val * Hbits)).take Hbits).getD (j * (M + 1) + i) false := by
                have hltH : j * (M + 1) + i < Hbits := by
                  have : (j + 1) * (M + 1) ≤ (M + 2) * (M + 1) := Nat.mul_le_mul_right _ hjLe
                  dsimp only [Hbits]; linarith
                rw [getD_pairWord]
                have h1 : ¬ (2 * n + 1 + q.val * Hbits + (j * (M + 1) + i)) < x.length := by omega
                have h2 : (2 * n + 1 + q.val * Hbits + (j * (M + 1) + i)) ≠ x.length := by omega
                have h3 : ¬ (2 * n + 1 + q.val * Hbits + (j * (M + 1) + i)) < 2 * x.length + 1 := by omega
                simp only [h1, h2, h3, ↓reduceIte, show 2 * n + 1 + q.val * Hbits + (j * (M + 1) + i) -
                  (2 * x.length + 1) = q.val * Hbits + (j * (M + 1) + i) by dsimp only [n]; omega]
                simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hltH, List.getElem?_drop]
              have hWitBit : wBig.getD (1 + q.val * Blk + (1 + i)) false =
                  ((blk.drop 1).take M).getD i false := by
                rw [← hBlkGet (1 + i) (by dsimp only [Blk]; omega)]
                simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hiM, List.getElem?_drop]
              rw [hInBit, hWitBit]
            have hBbit : y.getD (2 * n + 1 + q.val * Hbits + (j * (M + 1) + M)) false =
                ((rW.drop (q.val * Hbits)).take Hbits).getD (j * (M + 1) + M) false := by
              have hltH : j * (M + 1) + M < Hbits := by
                have : (j + 1) * (M + 1) ≤ (M + 2) * (M + 1) := Nat.mul_le_mul_right _ hjLe
                dsimp only [Hbits]; linarith
              rw [getD_pairWord]
              have h1 : ¬ (2 * n + 1 + q.val * Hbits + (j * (M + 1) + M)) < x.length := by omega
              have h2 : (2 * n + 1 + q.val * Hbits + (j * (M + 1) + M)) ≠ x.length := by omega
              have h3 : ¬ (2 * n + 1 + q.val * Hbits + (j * (M + 1) + M)) < 2 * x.length + 1 := by omega
              simp only [h1, h2, h3, ↓reduceIte, show 2 * n + 1 + q.val * Hbits + (j * (M + 1) + M) -
                (2 * x.length + 1) = q.val * Hbits + (j * (M + 1) + M) by dsimp only [n]; omega]
              simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hltH, List.getElem?_drop]
            rw [hFilterEq]
            simp only [NatExpr.eval, List.getD_cons_zero, List.getD_cons_succ, hnEval, hMEval, hHEval]
            rw [hBbit]
          constructor
          · intro hall j hj
            exact (hRowEq j hj).mp (hall j (lt_of_lt_of_le hj hqDivBnd) hj)
          · intro hall j _ hj
            exact (hRowEq j hj).mpr (hall j hj)
        · -- `runPA` matches `pA.eval0 (pairWord x w_q) u_q`
          let wq := (blk.drop 1).take M
          let uq := (blk.drop (1 + M)).take U
          have hblkLen : blk.length = Blk := by
            simp only [blk, List.length_take, List.length_drop, hwLen]
            omega
          have hwqLen : wq.length = M := by
            simp only [wq, List.length_take, List.length_drop, hblkLen, Blk]; omega
          have huqLen : uq.length = U := by
            simp only [uq, List.length_take, List.length_drop, hblkLen, Blk]; omega
          let zq := pairWord x wq
          have hzqLen : zq.length = 2 * n + 1 + M := by simp [zq, pairWord_length, n, hwqLen]
          have hBndPA : 2 * (2 * n + 1 + M) + (1 + U) ≤
              (((PolyBound.mk 4 1).add (m.mul (PolyBound.const 2))).add U_bnd).eval
                (y.length + wBig.length) := by
            have h1 := PolyBound.eval_add_ge ((PolyBound.mk 4 1).add (m.mul (PolyBound.const 2)))
              U_bnd (y.length + wBig.length)
            have h2 := PolyBound.eval_add_ge (PolyBound.mk 4 1) (m.mul (PolyBound.const 2))
              (y.length + wBig.length)
            have h41 : (PolyBound.mk 4 1).eval (y.length + wBig.length) =
                4 * (y.length + wBig.length + 1) := by simp [PolyBound.eval]
            have hm2 : (m.mul (PolyBound.const 2)).eval (y.length + wBig.length) =
                m.eval (y.length + wBig.length) * 2 := by
              rw [PolyBound.eval_mul_eq, PolyBound.eval_const]
            have hMle : M ≤ m.eval (y.length + wBig.length) := m.eval_mono (by omega)
            have hUle' : U ≤ U_bnd.eval (y.length + wBig.length) :=
              le_trans hUle (U_bnd.eval_mono (by omega))
            omega
          have hminPA : min ((((PolyBound.mk 4 1).add (m.mul (PolyBound.const 2))).add U_bnd).eval
              (y.length + wBig.length)) (2 * (2 * n + 1 + M) + (1 + U)) =
              2 * (2 * n + 1 + M) + (1 + U) := Nat.min_eq_right hBndPA
          have hbuilt : (List.ofFn fun t : Fin (min
              ((((PolyBound.mk 4 1).add (m.mul (PolyBound.const 2))).add U_bnd).eval
                (y.length + wBig.length))
              ((NatExpr.add (.mul (.const 2) (.add (.mul (.const 2) nE) (.add (.const 1) mE)))
                (.add (.const 1) uE)).eval y wBig [q.val])) =>
              (WordProg.letNat (.add (.mul (.const 2) nE) (.add (.const 1) mE))
                (.ite (.neg (.le (.var 0) (.var 1)))
                  (.const true)
                  (.ite (.eq (.var 1) (.var 0))
                    (.const false)
                    (.ite (.neg (.le (.add (.mul (.const 2) (.var 0)) (.const 1)) (.var 1)))
                      (.letNat (.sub (.var 1) (.add (.var 0) (.const 1)))
                        (.ite (.neg (.le nE (.var 0)))
                          (.const true)
                          (.ite (.eq (.var 0) nE)
                            (.const false)
                            (.ite (.neg (.le (.add (.mul (.const 2) nE) (.const 1)) (.var 0)))
                              (.inBit (.add (.add nE (.const 1)) (.sub (.var 0) (.add nE (.const 1)))))
                              (.witBit (.add (.add (.const 1) (.mul (.var 3) blkE))
                                (.add (.const 1) (.sub (.var 0) (.add (.mul (.const 2) nE) (.const 1))))))))))
                      (.witBit (.add (.add (.const 1) (.mul (.var 2) blkE))
                        (.add (.add (.const 1) mE)
                          (.sub (.var 1) (.add (.mul (.const 2) (.var 0)) (.const 1)))))))))).eval
                y wBig [t.val, q.val]) = pairWord zq uq := by
            have hLenE : (NatExpr.add (.mul (.const 2) (.add (.mul (.const 2) nE) (.add (.const 1) mE)))
                (.add (.const 1) uE)).eval y wBig [q.val] = 2 * (2 * n + 1 + M) + (1 + U) := by
              simp only [NatExpr.eval, hnEval, hMEval, hUEval]; omega
            apply List.ext_getElem
            · rw [List.length_ofFn, hLenE, hminPA, pairWord_length, hzqLen, huqLen]; omega
            · intro t ht1 ht2
              rw [List.getElem_ofFn]
              have hgetP : (pairWord zq uq)[t]'ht2 = (pairWord zq uq).getD t false := by
                simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht2]
              rw [hgetP, getD_pairWord, hzqLen]
              simp only [WordProg.eval, NatExpr.eval, List.getD_cons_zero, List.getD_cons_succ,
                hnEval, hMEval, hBlkEval, show 2 * n + (1 + M) = 2 * n + 1 + M by omega]
              by_cases h1 : t < 2 * n + 1 + M
              · simp [h1, show ¬ (2 * n + 1 + M) ≤ t by omega]
              · by_cases h2 : t = 2 * n + 1 + M
                · subst h2; simp
                · by_cases h3 : t < 2 * (2 * n + 1 + M) + 1
                  · simp only [h1, h2, h3, show 2 * n + 1 + M ≤ t by omega,
                      show ¬ 2 * (2 * n + 1 + M) + 1 ≤ t by omega, decide_true, decide_false,
                      Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
                    set s := t - (2 * n + 1 + M + 1)
                    conv_rhs =>
                      rw [show zq.getD s false = (pairWord x wq).getD s false from rfl,
                        getD_pairWord]
                    by_cases hs1 : s < n
                    · simp [show x.length = n from rfl, hs1, show ¬ n ≤ s by omega]
                    · by_cases hs2 : s = n
                      · simp [show x.length = n from rfl, hs2]
                      · by_cases hs3 : s < 2 * n + 1
                        · simp only [show x.length = n from rfl, hs1, hs2, hs3,
                            show n ≤ s by omega, show ¬ 2 * n + 1 ≤ s by omega,
                            decide_true, decide_false, Bool.not_true, Bool.not_false,
                            Bool.false_eq_true, ↓reduceIte]
                          rw [getD_pairWord]
                          have hx1 : ¬ n + 1 + (s - (n + 1)) < n := by omega
                          have hx2 : n + 1 + (s - (n + 1)) ≠ n := by omega
                          have hx3 : n + 1 + (s - (n + 1)) < 2 * n + 1 := by omega
                          simp only [n, hx1, hx2, hx3, ↓reduceIte, Nat.add_sub_cancel_left]
                        · simp only [show x.length = n from rfl, hs1, hs2, hs3,
                            show n ≤ s by omega, show 2 * n + 1 ≤ s by omega,
                            decide_true, decide_false, Bool.not_true, Bool.false_eq_true,
                            ↓reduceIte]
                          have hsW : s - (2 * n + 1) < M := by omega
                          rw [← hBlkGet (1 + (s - (2 * n + 1))) (by dsimp only [Blk]; omega)]
                          simp only [wq, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hsW,
                            List.getElem?_drop]
                  · simp only [h1, h2, h3, show 2 * n + 1 + M ≤ t by omega,
                      show 2 * (2 * n + 1 + M) + 1 ≤ t by omega, decide_true, decide_false,
                      Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                    have huIdx : t - (2 * (2 * n + 1 + M) + 1) < U := by
                      rw [List.length_ofFn, hLenE, hminPA] at ht1; omega
                    rw [← hBlkGet (1 + M + (t - (2 * (2 * n + 1 + M) + 1)))
                      (by dsimp only [Blk]; omega)]
                    simp only [uq, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt huIdx,
                      List.getElem?_drop]
          change (WordProg.unpackPairInClean pA).eval
            (((List.ofFn fun t : Fin (min _ _) => _).drop 0).take
              (List.ofFn fun t : Fin (min _ _) => _).length)
            ((y.drop 0).take 0) [] = pA.eval0 zq uq
          rw [hbuilt, List.drop_zero, List.drop_zero, List.take_length, List.take_zero]
          exact WordProg.eval_unpackPairInClean pA zq uq [] []
    -- Now count accepting `w : Fin (2 ^ W)` by splitting `W = 1 + T * Blk + (W - Tot)`.
    have hWsplit : W = (1 + T * Blk) + (W - Tot) := by dsimp only [Tot]; omega
    let eW : Fin (2 ^ W) ≃ (Fin 2 × Fin (2 ^ (T * Blk))) × Fin (2 ^ (W - Tot)) :=
      (Equiv.cast (congrArg (fun k => Fin (2 ^ k)) hWsplit)).trans
        ((splitFinEquiv (1 + T * Blk) (W - Tot)).trans
          (Equiv.prodCongr (splitFinEquiv 1 (T * Blk)) (Equiv.refl _)))
    have hBitsW : ∀ (b : Fin 2) (v : Fin (2 ^ (T * Blk))) (p : Fin (2 ^ (W - Tot))),
        bitsOfFin W (eW.symm ((b, v), p)) =
          [decide (b.val = 1)] ++ bitsOfFin (T * Blk) v ++ bitsOfFin (W - Tot) p := by
      intro b v p
      have hb : bitsOfFin 1 b = [decide (b.val = 1)] := by fin_cases b <;> rfl
      dsimp only [eW]
      rw [Equiv.symm_trans_apply, Equiv.symm_trans_apply, Equiv.prodCongr_symm]
      simp only [Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.coe_refl, Prod.map_apply, id_eq]
      rw [bitsOfFin_equiv_cast_symm hWsplit, bitsOfFin_splitFinEquiv_symm,
        bitsOfFin_splitFinEquiv_symm, hb]
    have hEvalW : ∀ (b : Fin 2) (v : Fin (2 ^ (T * Blk))) (p : Fin (2 ^ (W - Tot))),
        pB.eval0 y (bitsOfFin W (eW.symm ((b, v), p))) = true ↔
          (p.val = 0 ∧
            if b.val = 1 then v.val = 0
            else ∀ q : Fin T,
              let blk := ((bitsOfFin (T * Blk) v).drop (q.val * Blk)).take Blk
              (if blk.getD 0 false then
                decide (∀ t < M + U, blk.getD (1 + t) false = false)
              else
                wordAffinePass M (q.val / K) ((rW.drop (q.val * Hbits)).take Hbits)
                  ((blk.drop 1).take M) &&
                pA.eval0 (pairWord x ((blk.drop 1).take M)) ((blk.drop (1 + M)).take U)) = true) := by
      intro b v p
      let wBig := bitsOfFin W (eW.symm ((b, v), p))
      have hwLen : wBig.length = W := bitsOfFin_length _ _
      have hwEq : wBig = [decide (b.val = 1)] ++ bitsOfFin (T * Blk) v ++ bitsOfFin (W - Tot) p :=
        hBitsW b v p
      have hTrail : (WordProg.witAllFalse mB totE (.sub .witLen totE)).eval y wBig [] = true ↔
          p.val = 0 := by
        have hBnd : W - Tot ≤ mB.eval (y.length + W) :=
          le_trans (Nat.sub_le W Tot) (mB.eval_mono (by omega))
        rw [WordProg.eval_witAllFalse _ _ _ _ _ _
          (by simpa [NatExpr.eval, hwLen, hTotEval] using hBnd)]
        simp only [NatExpr.eval, hwLen, hTotEval]
        constructor
        · intro hall
          apply Nat.eq_of_testBit_eq
          intro j
          rw [Nat.zero_testBit]
          by_cases hj : j < W - Tot
          · have h1 := hall j hj
            rw [hwEq, List.getD_eq_getElem?_getD,
              List.getElem?_append_right (by simp [Tot]; omega), List.length_append,
              List.length_singleton, bitsOfFin_length,
              show Tot + j - (1 + T * Blk) = j by dsimp only [Tot]; omega,
              bitsOfFin_getElem? (W - Tot) p hj, Option.getD_some] at h1
            exact h1
          · exact Nat.testBit_eq_false_of_lt
              (lt_of_lt_of_le p.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
        · intro hp0 j hj
          rw [hwEq, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by simp [Tot]; omega), List.length_append,
            List.length_singleton, bitsOfFin_length,
            show Tot + j - (1 + T * Blk) = j by dsimp only [Tot]; omega,
            bitsOfFin_getElem? (W - Tot) p hj, Option.getD_some, hp0, Nat.zero_testBit]
      simp only [pB, WordProg.eval0, WordProg.eval, Bool.and_eq_true]
      rw [hTrail]
      refine and_congr_right fun _ => ?_
      have hbGet : (bitsOfFin W (eW.symm ((b, v), p))).getD 0 false = decide (b.val = 1) := by
        change wBig.getD 0 false = decide (b.val = 1); rw [hwEq]; simp
      simp only [NatExpr.eval, hbGet]
      fin_cases b
      · dsimp only
        rw [show decide ((⟨0, by decide⟩ : Fin 2).val = 1) = false from rfl]
        simp only [show ¬ ((⟨0, by decide⟩ : Fin 2).val = 1) by decide,
          Bool.false_eq_true, ↓reduceIte]
        have hTBnd : T ≤ T_bnd.eval (y.length + W) := le_trans hTle (T_bnd.eval_mono (by omega))
        rw [WordProg.eval_allRange]
        simp only [hTEval]
        constructor
        · intro hall q
          have h1 := hall q.val (lt_of_lt_of_le q.isLt (by rwa [bitsOfFin_length])) q.isLt
          rw [hEvalBlock (bitsOfFin W (eW.symm ((⟨0, by decide⟩, v), p))) q (bitsOfFin_length _ _)] at h1
          have hblkEq : ((bitsOfFin W (eW.symm ((⟨0, by decide⟩, v), p))).drop (1 + q.val * Blk)).take Blk =
              ((bitsOfFin (T * Blk) v).drop (q.val * Blk)).take Blk := by
            rw [hBitsW ⟨0, by decide⟩ v p, List.append_assoc, ← List.drop_drop,
              List.drop_left' List.length_singleton,
              List.drop_append_of_le_length (by
                rw [bitsOfFin_length]
                have h1 : (q.val + 1) * Blk ≤ T * Blk := Nat.mul_le_mul_right _ q.isLt
                have h2 : (q.val + 1) * Blk = q.val * Blk + Blk := Nat.succ_mul _ _
                omega)]
            rw [List.take_append_of_le_length (by
              rw [List.length_drop, bitsOfFin_length]
              have : (q.val + 1) * Blk ≤ T * Blk := Nat.mul_le_mul_right _ q.isLt
              have : (q.val + 1) * Blk = q.val * Blk + Blk := Nat.succ_mul _ _
              omega)]
          rwa [hblkEq] at h1
        · intro hall q _ hq
          rw [hEvalBlock (bitsOfFin W (eW.symm ((⟨0, by decide⟩, v), p))) ⟨q, hq⟩ (bitsOfFin_length _ _)]
          have hblkEq : ((bitsOfFin W (eW.symm ((⟨0, by decide⟩, v), p))).drop (1 + q * Blk)).take Blk =
              ((bitsOfFin (T * Blk) v).drop (q * Blk)).take Blk := by
            rw [hBitsW ⟨0, by decide⟩ v p, List.append_assoc, ← List.drop_drop,
              List.drop_left' List.length_singleton,
              List.drop_append_of_le_length (by
                rw [bitsOfFin_length]
                have : (q + 1) * Blk ≤ T * Blk := Nat.mul_le_mul_right _ hq
                have : (q + 1) * Blk = q * Blk + Blk := Nat.succ_mul _ _
                omega)]
            rw [List.take_append_of_le_length (by
              rw [List.length_drop, bitsOfFin_length]
              have : (q + 1) * Blk ≤ T * Blk := Nat.mul_le_mul_right _ hq
              have : (q + 1) * Blk = q * Blk + Blk := Nat.succ_mul _ _
              omega)]
          rw [hblkEq]
          exact hall ⟨q, hq⟩
      · dsimp only
        rw [show decide ((⟨1, by decide⟩ : Fin 2).val = 1) = true from rfl]
        simp only [↓reduceIte]
        have hBndV : T * Blk ≤ mB.eval (y.length + W) :=
          le_trans (by dsimp only [Tot]; omega) (le_trans hTotW (mB.eval_mono (by omega)))
        rw [WordProg.eval_witAllFalse _ _ _ _ _ _
          (by simpa [NatExpr.eval, hTEval, hBlkEval, bitsOfFin_length] using hBndV)]
        simp only [NatExpr.eval, hTEval, hBlkEval]
        constructor
        · intro hall
          apply Nat.eq_of_testBit_eq
          intro j
          rw [Nat.zero_testBit]
          by_cases hj : j < T * Blk
          · have h1 := hall j hj
            rw [hBitsW ⟨1, by decide⟩ v p, List.append_assoc, List.getD_eq_getElem?_getD,
              List.getElem?_append_right (by simp), List.length_singleton, Nat.add_sub_cancel_left,
              List.getElem?_append_left (by simp [hj]), bitsOfFin_getElem? (T * Blk) v hj,
              Option.getD_some] at h1
            exact h1
          · exact Nat.testBit_eq_false_of_lt
              (lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
        · intro hv0 j hj
          rw [hBitsW ⟨1, by decide⟩ v p, List.append_assoc, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by simp), List.length_singleton, Nat.add_sub_cancel_left,
            List.getElem?_append_left (by simp [hj]), bitsOfFin_getElem? (T * Blk) v hj,
            Option.getD_some, hv0, Nat.zero_testBit]
    -- Count accepting witnesses for `b = 1` (`1`) plus `b = 0` (`∏ q, (1 + accQ rW q)`).
    let Pblk : Fin T → Word → Bool := fun q blk =>
      if blk.getD 0 false then
        decide (∀ t < M + U, blk.getD (1 + t) false = false)
      else
        wordAffinePass M (q.val / K) ((rW.drop (q.val * Hbits)).take Hbits) ((blk.drop 1).take M) &&
        pA.eval0 (pairWord x ((blk.drop 1).take M)) ((blk.drop (1 + M)).take U)
    have hBlkCard : ∀ q : Fin T,
        (Finset.univ.filter fun u : Fin (2 ^ Blk) => Pblk q (bitsOfFin Blk u) = true).card =
          1 + accQ rW q := by
      intro q
      let eB : Fin (2 ^ Blk) ≃ Fin 2 × (Fin (2 ^ M) × Fin (2 ^ U)) :=
        (splitFinEquiv 1 (M + U)).trans (Equiv.prodCongr (Equiv.refl _) (splitFinEquiv M U))
      have hBbits : ∀ (b : Fin 2) (w : Fin (2 ^ M)) (u : Fin (2 ^ U)),
          bitsOfFin Blk (eB.symm (b, (w, u))) =
            [decide (b.val = 1)] ++ bitsOfFin M w ++ bitsOfFin U u := by
        intro b w u
        have hb : bitsOfFin 1 b = [decide (b.val = 1)] := by fin_cases b <;> rfl
        dsimp only [eB]
        rw [Equiv.symm_trans_apply, Equiv.prodCongr_symm]
        simp only [Equiv.prodCongr_apply, Equiv.refl_symm, Prod.map_apply]
        rw [bitsOfFin_splitFinEquiv_symm, show (Equiv.refl (Fin (2 ^ 1))) b = b from rfl,
          bitsOfFin_splitFinEquiv_symm, hb, ← List.append_assoc]
      have hbij : (Finset.univ.filter fun u : Fin (2 ^ Blk) => Pblk q (bitsOfFin Blk u) = true).card =
          (Finset.univ.filter fun t : Fin 2 × (Fin (2 ^ M) × Fin (2 ^ U)) =>
            Pblk q (bitsOfFin Blk (eB.symm t)) = true).card := by
        refine Finset.card_bij (fun u _ => eB u) (fun u hu => ?_) (fun _ _ _ _ he => eB.injective he)
          (fun t ht => ⟨eB.symm t, ?_, eB.apply_symm_apply t⟩)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
          simpa [eB.symm_apply_apply] using hu
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
          exact ht
      rw [hbij, Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_two, Nat.add_comm]
      congr 1
      · -- `b = 1`: unique `(0, 0)`
        rw [← Finset.card_filter]
        have hsing : (Finset.univ.filter fun wu : Fin (2 ^ M) × Fin (2 ^ U) =>
            Pblk q (bitsOfFin Blk (eB.symm (1, wu))) = true) =
            {(⟨0, Nat.two_pow_pos M⟩, ⟨0, Nat.two_pow_pos U⟩)} := by
          ext ⟨w, u⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Prod.mk.injEq, Fin.ext_iff, hBbits 1 w u, Pblk]
          rw [show decide ((1 : Fin 2).val = 1) = true from rfl, List.append_assoc]
          simp only [List.cons_append, List.nil_append, List.getD_cons_zero, ↓reduceIte,
            decide_eq_true_eq]
          constructor
          · intro hall
            constructor
            · apply Nat.eq_of_testBit_eq; intro j; rw [Nat.zero_testBit]
              by_cases hj : j < M
              · have h1 := hall j (by omega)
                rw [show (true :: (bitsOfFin M w ++ bitsOfFin U u)).getD (1 + j) false =
                    (bitsOfFin M w ++ bitsOfFin U u).getD j false by
                  rw [show 1 + j = j + 1 by omega]; rfl] at h1
                rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hj]),
                  bitsOfFin_getElem? M w hj, Option.getD_some] at h1
                exact h1
              · exact Nat.testBit_eq_false_of_lt
                  (lt_of_lt_of_le w.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
            · apply Nat.eq_of_testBit_eq; intro j; rw [Nat.zero_testBit]
              by_cases hj : j < U
              · have h1 := hall (M + j) (by omega)
                rw [show (true :: (bitsOfFin M w ++ bitsOfFin U u)).getD (1 + (M + j)) false =
                    (bitsOfFin M w ++ bitsOfFin U u).getD (M + j) false by
                  rw [show 1 + (M + j) = (M + j) + 1 by omega]; rfl] at h1
                rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp),
                  bitsOfFin_length, Nat.add_sub_cancel_left,
                  bitsOfFin_getElem? U u hj, Option.getD_some] at h1
                exact h1
              · exact Nat.testBit_eq_false_of_lt
                  (lt_of_lt_of_le u.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
          · rintro ⟨hw0, hu0⟩ t ht
            rw [show (true :: (bitsOfFin M w ++ bitsOfFin U u)).getD (1 + t) false =
                (bitsOfFin M w ++ bitsOfFin U u).getD t false by
              rw [show 1 + t = t + 1 by omega]; rfl]
            by_cases htm : t < M
            · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [htm]),
                bitsOfFin_getElem? M w htm, Option.getD_some, hw0, Nat.zero_testBit]
            · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega),
                bitsOfFin_length, bitsOfFin_getElem? U u (by omega), Option.getD_some, hu0,
                Nat.zero_testBit]
        rw [hsing, Finset.card_singleton]
      · -- `b = 0`: `accQ rW q`
        rw [← Finset.card_filter]
        congr 1; ext ⟨w, u⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hBbits 0 w u, Pblk]
        rw [show decide ((0 : Fin 2).val = 1) = false from rfl, List.append_assoc]
        simp only [List.cons_append, List.nil_append, List.getD_cons_zero, Bool.false_eq_true,
          ↓reduceIte, Bool.and_eq_true]
        have hd1 : ((false :: (bitsOfFin M w ++ bitsOfFin U u)).drop 1).take M = bitsOfFin M w := by
          simp [List.take_left' (bitsOfFin_length M w)]
        have hd2 : ((false :: (bitsOfFin M w ++ bitsOfFin U u)).drop (1 + M)).take U =
            bitsOfFin U u := by
          rw [show 1 + M = M + 1 by omega, List.drop_succ_cons,
            List.drop_left' (bitsOfFin_length M w), List.take_of_length_le (by simp)]
        rw [hd1, hd2]
    unfold accCount
    have hbijW : (Finset.univ.filter fun w : Fin (2 ^ W) => pB.eval0 y (bitsOfFin W w) = true).card =
        (Finset.univ.filter fun t : (Fin 2 × Fin (2 ^ (T * Blk))) × Fin (2 ^ (W - Tot)) =>
          pB.eval0 y (bitsOfFin W (eW.symm t)) = true).card := by
      refine Finset.card_bij (fun w _ => eW w) (fun w hw => ?_) (fun _ _ _ _ he => eW.injective he)
        (fun t ht => ⟨eW.symm t, ?_, eW.apply_symm_apply t⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        simpa [eW.symm_apply_apply] using hw
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        exact ht
    rw [show mB.eval y.length = W from rfl, hbijW, Finset.card_filter, Fintype.sum_prod_type]
    have hSumP : ∀ bv : Fin 2 × Fin (2 ^ (T * Blk)),
        (∑ p : Fin (2 ^ (W - Tot)), if pB.eval0 y (bitsOfFin W (eW.symm (bv, p))) = true then 1 else 0) =
        if (if bv.1.val = 1 then bv.2.val = 0
            else ∀ q : Fin T, Pblk q (((bitsOfFin (T * Blk) bv.2).drop (q.val * Blk)).take Blk) = true)
        then 1 else 0 := by
      intro ⟨b, v⟩
      rw [← Finset.card_filter]
      by_cases hcond : (if b.val = 1 then v.val = 0
          else ∀ q : Fin T, Pblk q (((bitsOfFin (T * Blk) v).drop (q.val * Blk)).take Blk) = true)
      · simp only [hcond, ↓reduceIte]
        have hsing : (Finset.univ.filter fun p : Fin (2 ^ (W - Tot)) =>
            pB.eval0 y (bitsOfFin W (eW.symm ((b, v), p))) = true) =
            {⟨0, Nat.two_pow_pos _⟩} := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff, hEvalW b v p]
          exact ⟨fun h => h.1, fun hp0 => ⟨hp0, hcond⟩⟩
        rw [hsing, Finset.card_singleton]
      · simp only [hcond, ↓reduceIte]
        have hemp : (Finset.univ.filter fun p : Fin (2 ^ (W - Tot)) =>
            pB.eval0 y (bitsOfFin W (eW.symm ((b, v), p))) = true) = ∅ := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rw [hEvalW b v p]; tauto
        rw [hemp, Finset.card_empty]
    simp_rw [hSumP]
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Nat.add_comm]
    congr 1
    · rw [← Finset.card_filter]
      have hsing : (Finset.univ.filter fun v : Fin (2 ^ (T * Blk)) => v.val = 0) =
          {⟨0, Nat.two_pow_pos _⟩} := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      simp only [Fin.isValue, Fin.val_one, ↓reduceIte, hsing, Finset.card_singleton]
    · simp only [Fin.isValue, show ¬ ((0 : Fin 2).val = 1) by decide, ↓reduceIte, ← Finset.card_filter]
      rw [card_filter_blocks_prod Blk T Pblk]
      refine Finset.prod_congr rfl fun q _ => hBlkCard q
  -- Connect `accQ rW q % 2` to `(S.filter (wordAffinePass ...)).card % 2`!
  let S : Finset (Fin (2 ^ M)) :=
    Finset.univ.filter fun w : Fin (2 ^ M) => A (pairWord x (bitsOfFin M w)) = true
  have hAccQMod : ∀ (rW : Word) (q : Fin T),
      accQ rW q % 2 =
        (S.filter fun w => wordAffinePass M (q.val / K) ((rW.drop (q.val * Hbits)).take Hbits)
          (bitsOfFin M w) = true).card % 2 := by
    intro rW q
    have hsplit : accQ rW q = ∑ w : Fin (2 ^ M),
        if wordAffinePass M (q.val / K) ((rW.drop (q.val * Hbits)).take Hbits) (bitsOfFin M w) = true
        then accCount pA mA (pairWord x (bitsOfFin M w)) else 0 := by
      dsimp only [accQ]
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hw : wordAffinePass M (q.val / K) ((rW.drop (q.val * Hbits)).take Hbits) (bitsOfFin M w) = true
      · simp only [hw, true_and, ↓reduceIte, ← Finset.card_filter]
        have hlenW : (pairWord x (bitsOfFin M w)).length = 2 * n + 1 + M := by
          simp [pairWord_length, n]
        have hUeq : mA.eval (pairWord x (bitsOfFin M w)).length = U := by
          dsimp only [U]; rw [hlenW]
        unfold accCount
        generalize mA.eval (pairWord x (bitsOfFin M w)).length = U' at hUeq ⊢
        subst hUeq; rfl
      · simp [hw]
    rw [hsplit, Finset.sum_nat_mod]
    have hCong : ∑ w : Fin (2 ^ M),
        (if wordAffinePass M (q.val / K) ((rW.drop (q.val * Hbits)).take Hbits) (bitsOfFin M w) = true
          then accCount pA mA (pairWord x (bitsOfFin M w)) else 0) % 2 =
        (S.filter fun w => wordAffinePass M (q.val / K) ((rW.drop (q.val * Hbits)).take Hbits)
          (bitsOfFin M w) = true).card := by
      rw [Finset.card_filter]
      trans (∑ w : Fin (2 ^ M),
        if A (pairWord x (bitsOfFin M w)) = true ∧
           wordAffinePass M (q.val / K) ((rW.drop (q.val * Hbits)).take Hbits) (bitsOfFin M w) = true
        then 1 else 0)
      · refine Finset.sum_congr rfl fun w _ => ?_
        by_cases hw : wordAffinePass M (q.val / K) ((rW.drop (q.val * Hbits)).take Hbits) (bitsOfFin M w) = true
        · simp only [hw, ↓reduceIte, and_true]
          have hiff := hpA (pairWord x (bitsOfFin M w))
          cases hA : A (pairWord x (bitsOfFin M w))
          · simp only [hA, Bool.false_eq_true, false_iff, ↓reduceIte] at hiff ⊢
            omega
          · simp only [hA, true_iff, ↓reduceIte] at hiff ⊢
            exact hiff
        · simp [hw]
      · rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases hA : A (pairWord x (bitsOfFin M w)) = true <;> simp [hA]
    rw [hCong]
  -- Characterize `B (pairWord x (bitsOfFin R r)) = true ↔ ∃ q, accQ (bitsOfFin R r) q % 2 = 1`.
  have hBIff : ∀ r : Fin (2 ^ R),
      B (pairWord x (bitsOfFin R r)) = true ↔ ∃ q : Fin T, accQ (bitsOfFin R r) q % 2 = 1 := by
    intro r
    simp only [B, decide_eq_true_eq, hBacc r]
    have hProdMod : (∏ q : Fin T, (1 + accQ (bitsOfFin R r) q)) % 2 =
        if ∀ q : Fin T, accQ (bitsOfFin R r) q % 2 = 0 then 1 else 0 := by
      have hgen : ∀ (s : Finset (Fin T)),
          (∏ q ∈ s, (1 + accQ (bitsOfFin R r) q)) % 2 =
            if ∀ q ∈ s, accQ (bitsOfFin R r) q % 2 = 0 then 1 else 0 := by
        intro s
        refine Finset.induction_on s (by simp) fun a s ha ih => ?_
        rw [Finset.prod_insert ha, Nat.mul_mod, ih]
        by_cases hAll : ∀ q ∈ s, accQ (bitsOfFin R r) q % 2 = 0
        · rw [ite_eq_left_iff.mpr (fun h => absurd hAll h)]
          by_cases ha0 : accQ (bitsOfFin R r) a % 2 = 0
          · have hIns : ∀ q ∈ insert a s, accQ (bitsOfFin R r) q % 2 = 0 := by
              intro q hq; rcases Finset.mem_insert.mp hq with rfl | hqs; exact ha0; exact hAll q hqs
            rw [ite_eq_left_iff.mpr (fun h => absurd hIns h)]
            omega
          · have hNotIns : ¬ ∀ q ∈ insert a s, accQ (bitsOfFin R r) q % 2 = 0 := fun h =>
              ha0 (h a (Finset.mem_insert_self a s))
            rw [ite_eq_right_iff.mpr (fun h => absurd h hNotIns)]
            omega
        · have hnot : ¬ ∀ q ∈ insert a s, accQ (bitsOfFin R r) q % 2 = 0 := fun h =>
            hAll fun q hq => h q (Finset.mem_insert_of_mem hq)
          rw [ite_eq_right_iff.mpr (fun h => absurd h hAll),
            ite_eq_right_iff.mpr (fun h => absurd h hnot)]
          simp
      simpa using hgen Finset.univ
    rw [Nat.add_mod, hProdMod]
    by_cases hAll : ∀ q : Fin T, accQ (bitsOfFin R r) q % 2 = 0
    · rw [ite_eq_left_iff.mpr (fun h => absurd hAll h)]
      constructor
      · intro h; omega
      · rintro ⟨q, hq⟩; have := hAll q; omega
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hAll)]
      constructor
      · intro _
        obtain ⟨q, hq⟩ := Classical.not_forall.mp hAll
        exact ⟨q, by omega⟩
      · intro _; decide
  -- Split on whether `S` is empty (`L x = false`) or nonempty (`L x = true`)!
  have hSiff : L x = true ↔ 0 < S.card := hL x
  by_cases hLx : L x = true
  · have hSpos : 0 < S.card := hSiff.mp hLx
    obtain ⟨htLe, hIso⟩ := wordAffinePass_isolation_bits M S hSpos
    let tStar := Nat.log 2 S.card + 2
    have hBadSub : (Finset.univ.filter fun r : Fin (2 ^ R) =>
        B (pairWord x (bitsOfFin R r)) ≠ L x).card ≤
        (Finset.univ.filter fun r : Fin (2 ^ R) =>
          ∀ c : Fin K,
            (S.filter fun w => wordAffinePass M tStar
              ((((bitsOfFin R r).drop (tStar * K * Hbits)).take (K * Hbits)).drop (c.val * Hbits) |>.take Hbits)
              (bitsOfFin M w) = true).card ≠ 1).card := by
      refine Finset.card_le_card fun r hr => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hLx] at hr ⊢
      intro c hc1
      apply hr
      rw [hBIff r]
      have hqLt : tStar * K + c.val < T := by
        have h1 : (tStar + 1) * K ≤ (M + 3) * K := Nat.mul_le_mul_right K (by omega)
        have h2 : (tStar + 1) * K = tStar * K + K := Nat.succ_mul tStar K
        dsimp only [T]; omega
      refine ⟨⟨tStar * K + c.val, hqLt⟩, ?_⟩
      rw [hAccQMod]
      have hdiv : (tStar * K + c.val) / K = tStar := by
        have hKpos : 0 < K := by dsimp only [K, E1, e1]; have := e.eval_atLeastOne_pos n; omega
        rw [Nat.mul_comm, Nat.mul_add_div hKpos, Nat.div_eq_of_lt c.isLt, Nat.add_zero]
      have hslice : ((bitsOfFin R r).drop ((tStar * K + c.val) * Hbits)).take Hbits =
          ((((bitsOfFin R r).drop (tStar * K * Hbits)).take (K * Hbits)).drop (c.val * Hbits)).take Hbits := by
        rw [Nat.add_mul, ← List.drop_drop, List.drop_take, List.take_take]
        have hmin : min Hbits (K * Hbits - c.val * Hbits) = Hbits := by
          apply Nat.min_eq_left
          have : (c.val + 1) * Hbits ≤ K * Hbits := Nat.mul_le_mul_right Hbits c.isLt
          have : (c.val + 1) * Hbits = c.val * Hbits + Hbits := Nat.succ_mul _ _
          omega
        rw [hmin]
      rw [hdiv, hslice, hc1]
    -- Compute the cardinality of the subwindow filter using `card_filter_subwindow` + `card_filter_blocks_prod`!
    have hWinLe : tStar * K * Hbits + K * Hbits ≤ R := by
      have h1 : (tStar + 1) * K ≤ T := by
        dsimp only [T]; exact Nat.mul_le_mul_right K (by omega)
      have h2 : (tStar + 1) * K * Hbits ≤ T * Hbits := Nat.mul_le_mul_right Hbits h1
      have h3 : (tStar + 1) * K * Hbits = tStar * K * Hbits + K * Hbits := by ring
      omega
    let Qbad : Word → Bool := fun hW =>
      decide ((S.filter fun w => wordAffinePass M tStar hW (bitsOfFin M w) = true).card ≠ 1)
    let Qwin : Word → Bool := fun blk =>
      decide (∀ c : Fin K, Qbad ((blk.drop (c.val * Hbits)).take Hbits) = true)
    have hWinCard := card_filter_subwindow (tStar * K * Hbits) (K * Hbits) R hWinLe Qwin
    have hWinProd : (Finset.univ.filter fun u : Fin (2 ^ (K * Hbits)) =>
        Qwin (bitsOfFin (K * Hbits) u) = true).card =
        ((Finset.univ.filter fun h : Fin (2 ^ Hbits) => Qbad (bitsOfFin Hbits h) = true).card) ^ K := by
      have h1 : (Finset.univ.filter fun u : Fin (2 ^ (K * Hbits)) =>
          Qwin (bitsOfFin (K * Hbits) u) = true) =
          (Finset.univ.filter fun u : Fin (2 ^ (K * Hbits)) =>
            ∀ c : Fin K, Qbad (((bitsOfFin (K * Hbits) u).drop (c.val * Hbits)).take Hbits) = true) := by
        ext u; simp [Qwin]
      rw [h1, card_filter_blocks_prod Hbits K (fun _ => Qbad), Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
    have hSingleBad : 8 * (Finset.univ.filter fun h : Fin (2 ^ Hbits) =>
        Qbad (bitsOfFin Hbits h) = true).card ≤ 7 * 2 ^ Hbits := by
      have hIso' : 2 ^ Hbits ≤ 8 * (Finset.univ.filter fun h : Fin (2 ^ Hbits) =>
          (S.filter fun w => wordAffinePass M tStar (bitsOfFin Hbits h) (bitsOfFin M w) = true).card = 1).card :=
        hIso
      have hSum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 ^ Hbits))))
        (p := fun h => (S.filter fun w => wordAffinePass M tStar (bitsOfFin Hbits h) (bitsOfFin M w) = true).card = 1)
      rw [Finset.card_univ, Fintype.card_fin] at hSum
      have hEqBad : (Finset.univ.filter fun h : Fin (2 ^ Hbits) => Qbad (bitsOfFin Hbits h) = true) =
          (Finset.univ.filter fun h : Fin (2 ^ Hbits) =>
            ¬ (S.filter fun w => wordAffinePass M tStar (bitsOfFin Hbits h) (bitsOfFin M w) = true).card = 1) := by
        ext h; simp [Qbad]
      rw [hEqBad]; omega
    have hPowBad : 8 ^ K * ((Finset.univ.filter fun h : Fin (2 ^ Hbits) =>
        Qbad (bitsOfFin Hbits h) = true).card) ^ K ≤ 7 ^ K * 2 ^ (K * Hbits) := by
      rw [← Nat.mul_pow]
      calc (8 * (Finset.univ.filter fun h : Fin (2 ^ Hbits) =>
              Qbad (bitsOfFin Hbits h) = true).card) ^ K
          ≤ (7 * 2 ^ Hbits) ^ K := Nat.pow_le_pow_left hSingleBad K
        _ = 7 ^ K * 2 ^ (K * Hbits) := by rw [Nat.mul_pow, ← pow_mul, Nat.mul_comm Hbits K]
    have hSubEq : (Finset.univ.filter fun r : Fin (2 ^ R) =>
        ∀ c : Fin K,
          (S.filter fun w => wordAffinePass M tStar
            ((((bitsOfFin R r).drop (tStar * K * Hbits)).take (K * Hbits)).drop (c.val * Hbits) |>.take Hbits)
            (bitsOfFin M w) = true).card ≠ 1) =
        (Finset.univ.filter fun r : Fin (2 ^ R) =>
          Qwin (((bitsOfFin R r).drop (tStar * K * Hbits)).take (K * Hbits)) = true) := by
      ext r; simp [Qwin, Qbad]
    rw [hSubEq] at hBadSub
    have h8K : 8 ^ K * (Finset.univ.filter fun r : Fin (2 ^ R) =>
        B (pairWord x (bitsOfFin R r)) ≠ L x).card ≤ 7 ^ K * 2 ^ R := by
      have h1 : 8 ^ K * (Finset.univ.filter fun r : Fin (2 ^ R) =>
          Qwin (((bitsOfFin R r).drop (tStar * K * Hbits)).take (K * Hbits)) = true).card * 2 ^ (K * Hbits) ≤
          7 ^ K * 2 ^ R * 2 ^ (K * Hbits) := by
        calc 8 ^ K * (Finset.univ.filter fun r : Fin (2 ^ R) =>
              Qwin (((bitsOfFin R r).drop (tStar * K * Hbits)).take (K * Hbits)) = true).card * 2 ^ (K * Hbits)
            = 8 ^ K * ((Finset.univ.filter fun r : Fin (2 ^ R) =>
                Qwin (((bitsOfFin R r).drop (tStar * K * Hbits)).take (K * Hbits)) = true).card *
                2 ^ (K * Hbits)) := by ring
          _ = 8 ^ K * ((Finset.univ.filter fun u : Fin (2 ^ (K * Hbits)) =>
                Qwin (bitsOfFin (K * Hbits) u) = true).card * 2 ^ R) := by rw [hWinCard]
          _ = (8 ^ K * ((Finset.univ.filter fun h : Fin (2 ^ Hbits) =>
                Qbad (bitsOfFin Hbits h) = true).card) ^ K) * 2 ^ R := by rw [hWinProd]; ring
          _ ≤ (7 ^ K * 2 ^ (K * Hbits)) * 2 ^ R := Nat.mul_le_mul_right _ hPowBad
          _ = 7 ^ K * 2 ^ R * 2 ^ (K * Hbits) := by ring
      have h2 := Nat.le_of_mul_le_mul_right h1 (Nat.two_pow_pos (K * Hbits))
      exact le_trans (Nat.mul_le_mul_left (8 ^ K) hBadSub) h2
    have hE1ge : e.eval n ≤ E1 := le_trans (le_max_right 1 _) (e.eval_atLeastOne_ge n)
    have hFinal8 : 8 ^ K * ((Finset.univ.filter fun r : Fin (2 ^ R) =>
        B (pairWord x (bitsOfFin R r)) ≠ L x).card * 2 ^ e.eval n) ≤ 8 ^ K * 2 ^ R := by
      calc 8 ^ K * ((Finset.univ.filter fun r : Fin (2 ^ R) =>
            B (pairWord x (bitsOfFin R r)) ≠ L x).card * 2 ^ e.eval n)
          = (8 ^ K * (Finset.univ.filter fun r : Fin (2 ^ R) =>
              B (pairWord x (bitsOfFin R r)) ≠ L x).card) * 2 ^ e.eval n := by ring
        _ ≤ (7 ^ K * 2 ^ R) * 2 ^ e.eval n := Nat.mul_le_mul_right _ h8K
        _ ≤ (7 ^ K * 2 ^ R) * 2 ^ E1 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hE1ge)
        _ = (2 ^ E1 * 7 ^ (6 * E1)) * 2 ^ R := by dsimp only [K]; ring
        _ ≤ 8 ^ (6 * E1) * 2 ^ R := Nat.mul_le_mul_right _ (two_mul_seven_pow_six_le E1)
        _ = 8 ^ K * 2 ^ R := rfl
    exact Nat.le_of_mul_le_mul_left hFinal8 (Nat.pow_pos (by decide))
  · -- `L x = false`, hence `S = ∅`, hence `B (pairWord x r) = false` for ALL `r` (`0` errors)!
    have hLxF : L x = false := by cases h : L x <;> simp_all
    have hSzero : S.card = 0 := by
      by_contra hne
      exact hLx (hSiff.mpr (Nat.pos_of_ne_zero hne))
    have hSemp : S = ∅ := Finset.card_eq_zero.mp hSzero
    have hEmpty : (Finset.univ.filter fun r : Fin (2 ^ R) =>
        B (pairWord x (bitsOfFin R r)) ≠ L x) = ∅ := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_not, hLxF]
      cases hBr : B (pairWord x (bitsOfFin R r))
      · rfl
      · obtain ⟨q, hq⟩ := (hBIff r).mp hBr
        rw [hAccQMod, hSemp] at hq
        simp at hq
    rw [hEmpty, Finset.card_empty, Nat.zero_mul]
    exact Nat.zero_le _

/-- **`∃ · (BP_{exp} · ⊕P) ⊆ BP_{exp} · ⊕P` (Union-Bound + Valiant–Vazirani Composition):**
Eliminates one existential quantifier over `BP_{exp} · ⊕P` by amplifying the inner error to
`2^{-(m(|x|) + e(|x|) + 2)}` (union-bounding over all `2^{m(|x|)}` witnesses) and applying
`existsOp_inParityP_subset_bpExpParityP` to the resulting `∃ · ⊕P` predicate. -/
theorem existsOp_bpExpParityP_subset_bpExpParityP {L : Lang}
    (h : ExistsOp (BPExpOp InParityP) L) : BPExpOp InParityP L := by
  obtain ⟨A, m, hA, hL⟩ := h
  intro e
  let eInner : PolyBound := m.add (e.add (PolyBound.const 2))
  obtain ⟨A0, rA, hA0, hErrA⟩ := hA eInner
  -- Outer `r` has length `rA' = rA.comp ((mk 2 1).add m)` so `rA.eval (2*n + 1 + m(n)) ≤ rA'.eval n`.
  let pairLenM : PolyBound := (PolyBound.mk 2 1).add m
  let rA' : PolyBound := rA.comp pairLenM
  -- Transducer `repackA0` mapping `pairWord (pairWord x r) w` to
  -- `pairWord (pairWord x (w.take m(|x|))) (r.take (rA.eval (2*|x|+1+m(|x|))))`.
  let repackA0 : WordTrans :=
    let n1E : NatExpr := .firstFalseIn (.const 0)
    -- `in` is `pairWord z w` where `z = pairWord x r` starts at `n1E + 1`!
    -- Inside `z`, `x.length = firstFalseIn (n1E + 1)`.
    let nE : NatExpr := .firstFalseIn (.add n1E (.const 1))
    let mE : NatExpr := .poly m nE
    let zLenE : NatExpr := .add (.mul (.const 2) nE) (.add (.const 1) mE)
    let rLenE : NatExpr := .poly rA zLenE
    { outBound := ((((PolyBound.mk 2 1).add ((PolyBound.mk 2 1).add m)).add rA').mul (PolyBound.const 2))
      outLenExpr := .add (.mul (.const 2) zLenE) (.add (.const 1) rLenE)
      outBit :=
        .letNat n1E
          (.letNat (.firstFalseIn (.add (.var 0) (.const 1)))
            (.letNat (.add (.mul (.const 2) (.var 0)) (.add (.const 1) (.poly m (.var 0))))
              -- var 0 = zLen, var 1 = n, var 2 = n1, var 3 = k
              (.ite (.neg (.le (.var 0) (.var 3)))
                (.const true)
                (.ite (.eq (.var 3) (.var 0))
                  (.const false)
                  (.ite (.neg (.le (.add (.mul (.const 2) (.var 0)) (.const 1)) (.var 3)))
                    -- bit `s = var 3 - (var 0 + 1)` of `pairWord x (w.take m(n))`:
                    (.letNat (.sub (.var 3) (.add (.var 0) (.const 1)))
                      (.ite (.neg (.le (.var 2) (.var 0)))
                        (.const true)
                        (.ite (.eq (.var 0) (.var 2))
                          (.const false)
                          (.ite (.neg (.le (.add (.mul (.const 2) (.var 2)) (.const 1)) (.var 0)))
                            -- `x[s - (n + 1)]` = `in[(n1 + 1) + (n + 1) + (s - (n + 1))]`
                            (.inBit (.add (.add (.var 3) (.const 1)) (.var 0)))
                            -- `w[s - (2*n + 1)]` = `in[(2*n1 + 1) + (s - (2*n + 1))]`
                            (.inBit (.add (.add (.mul (.const 2) (.var 3)) (.const 1))
                              (.sub (.var 0) (.add (.mul (.const 2) (.var 2)) (.const 1)))))))))
                    -- bit `s = var 3 - (2*zLen + 1)` of `r` = `in[(n1 + 1) + (2*n + 1) + s]`:
                    (.inBit (.add (.add (.var 2) (.const 1))
                      (.add (.add (.mul (.const 2) (.var 1)) (.const 1))
                        (.sub (.var 3) (.add (.mul (.const 2) (.var 0)) (.const 1))))))))))) }
  have hRepackEval : ∀ (x r w : Word),
      m.eval x.length ≤ w.length →
      rA.eval (2 * x.length + 1 + m.eval x.length) ≤ r.length →
      repackA0.eval (pairWord (pairWord x r) w) =
        pairWord (pairWord x (w.take (m.eval x.length)))
          (r.take (rA.eval (2 * x.length + 1 + m.eval x.length))) := by
    intro x r w hwLen hrLen
    let z := pairWord x r
    let y := pairWord z w
    let n := x.length
    let M := m.eval n
    let zLen := 2 * n + 1 + M
    let rLen := rA.eval zLen
    have hffY : firstFalseIdx y = z.length := firstFalseIdx_pairWord z w
    have hffZ : firstFalseIdx (y.drop (z.length + 1)) = n := by
      have hdrop : y.drop (z.length + 1) = z ++ w := by
        simp only [y, pairWord, List.append_assoc]
        have hlen1 : (List.replicate z.length true ++ [false]).length = z.length + 1 := by simp
        rw [← List.append_assoc (List.replicate z.length true) [false],
          List.drop_left' hlen1]
      rw [hdrop]
      have hzw : z ++ w = pairWord x (r ++ w) := by simp [z, pairWord, List.append_assoc]
      rw [hzw]
      exact firstFalseIdx_pairWord x (r ++ w)
    have hOutBnd : 2 * zLen + (1 + rLen) ≤ repackA0.outBound.eval y.length := by
      have hny : n ≤ y.length := by simp [y, z, pairWord_length, n]; omega
      have hMle : M ≤ m.eval y.length := m.eval_mono hny
      have hRle : rLen ≤ rA'.eval y.length := by
        have h1 : zLen ≤ pairLenM.eval y.length := by
          have h2 := PolyBound.eval_add_ge (PolyBound.mk 2 1) m y.length
          have h21 : (PolyBound.mk 2 1).eval y.length = 2 * (y.length + 1) := by simp [PolyBound.eval]
          dsimp only [pairLenM, zLen] at h2 ⊢; omega
        exact le_trans (rA.eval_mono h1) (rA.eval_comp_ge pairLenM y.length)
      dsimp only [repackA0]
      rw [PolyBound.eval_mul_eq, PolyBound.eval_const]
      have h1 := PolyBound.eval_add_ge ((PolyBound.mk 2 1).add ((PolyBound.mk 2 1).add m)) rA' y.length
      have h2 := PolyBound.eval_add_ge (PolyBound.mk 2 1) ((PolyBound.mk 2 1).add m) y.length
      have h3 := PolyBound.eval_add_ge (PolyBound.mk 2 1) m y.length
      have h21 : (PolyBound.mk 2 1).eval y.length = 2 * (y.length + 1) := by simp [PolyBound.eval]
      dsimp only [zLen] at h1 h2 h3 ⊢
      omega
    have hLenE : repackA0.outLenExpr.eval y [] [] = 2 * zLen + (1 + rLen) := by
      simp only [repackA0, NatExpr.eval, List.drop_zero, hffY, hffZ]
      have hAssoc : 2 * n + (1 + M) = zLen := by dsimp only [zLen]; omega
      rw [hAssoc]
    have hmin : min (repackA0.outBound.eval y.length) (repackA0.outLenExpr.eval y [] []) =
        2 * zLen + (1 + rLen) := by
      rw [hLenE, Nat.min_eq_right hOutBnd]
    let xw := pairWord x (w.take M)
    let rt := r.take rLen
    have hxwLen : xw.length = zLen := by
      dsimp only [xw, zLen, M, n]
      rw [pairWord_length, List.length_take, Nat.min_eq_left hwLen]
    have hrtLen : rt.length = rLen := by
      dsimp only [rt, rLen, zLen, M, n]
      rw [List.length_take, Nat.min_eq_left hrLen]
    unfold WordTrans.eval
    dsimp only
    change (List.ofFn fun k : Fin (min (repackA0.outBound.eval y.length)
        (repackA0.outLenExpr.eval y [] [])) => repackA0.outBit.eval y [] [k.val]) = _
    apply List.ext_getElem
    · rw [List.length_ofFn, hmin, pairWord_length, hxwLen, hrtLen]; omega
    · intro k hk1 hk2
      rw [List.getElem_ofFn]
      have hkLt : k < 2 * zLen + (1 + rLen) := by rw [List.length_ofFn, hmin] at hk1; exact hk1
      have hgetP : (pairWord xw rt)[k]'hk2 = (pairWord xw rt).getD k false := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2]; rfl
      rw [hgetP, getD_pairWord, hxwLen]
      simp only [repackA0, WordProg.eval, NatExpr.eval, List.getD_cons_zero, List.getD_cons_succ,
        List.drop_zero, hffY, hffZ]
      have hAssoc : 2 * n + (1 + M) = zLen := by dsimp only [zLen]; omega
      rw [show m.eval n = M from rfl, hAssoc]
      change (if (!decide (zLen ≤ k)) = true then true
        else if decide (k = zLen) = true then false
        else if (!decide (2 * zLen + 1 ≤ k)) = true then _ else _) = _
      by_cases h1 : k < zLen
      · simp [h1, show ¬ zLen ≤ k by omega]
      · by_cases h2 : k = zLen
        · subst h2; simp
        · by_cases h3 : k < 2 * zLen + 1
          · simp only [h1, h2, h3, show zLen ≤ k by omega, show ¬ 2 * zLen + 1 ≤ k by omega,
              decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
            let s := k - (zLen + 1)
            have hsLt : s < zLen := by dsimp only [s]; omega
            rw [show xw.getD s false = (pairWord x (w.take M)).getD s false from rfl]
            conv_rhs => rw [getD_pairWord]
            change (if (!decide (n ≤ s)) = true then true
              else if decide (s = n) = true then false
              else if (!decide (2 * n + 1 ≤ s)) = true then
                y.getD (z.length + 1 + s) false
              else y.getD (2 * z.length + 1 + (s - (2 * n + 1))) false) = _
            by_cases hs1 : s < n
            · simp [hs1, show x.length = n from rfl, show ¬ n ≤ s by omega]
            · by_cases hs2 : s = n
              · simp [hs2, show x.length = n from rfl]
              · by_cases hs3 : s < 2 * n + 1
                · simp only [hs1, hs2, hs3, show x.length = n from rfl, show n ≤ s by omega,
                    show ¬ 2 * n + 1 ≤ s by omega, decide_true, decide_false, Bool.not_true,
                    Bool.not_false, Bool.false_eq_true, ↓reduceIte]
                  have hzS : s < z.length := by simp [z, pairWord_length]; omega
                  rw [show y = pairWord z w from rfl, getD_pairWord]
                  have hy1 : ¬ z.length + 1 + s < z.length := by omega
                  have hy2 : z.length + 1 + s ≠ z.length := by omega
                  have hy3 : z.length + 1 + s < 2 * z.length + 1 := by omega
                  simp only [hy1, hy2, hy3, ↓reduceIte, Nat.add_sub_cancel_left]
                  change (pairWord x r).getD s false = x.getD (s - (n + 1)) false
                  rw [getD_pairWord]
                  simp [show x.length = n from rfl, hs1, hs2, hs3]
                · simp only [hs1, hs2, hs3, show x.length = n from rfl, show n ≤ s by omega,
                    show 2 * n + 1 ≤ s by omega, decide_true, decide_false, Bool.not_true,
                    Bool.false_eq_true, ↓reduceIte]
                  rw [show y = pairWord z w from rfl, getD_pairWord]
                  have hy1 : ¬ 2 * z.length + 1 + (s - (2 * n + 1)) < z.length := by omega
                  have hy2 : 2 * z.length + 1 + (s - (2 * n + 1)) ≠ z.length := by omega
                  have hy3 : ¬ 2 * z.length + 1 + (s - (2 * n + 1)) < 2 * z.length + 1 := by omega
                  simp only [hy1, hy2, hy3, ↓reduceIte, Nat.add_sub_cancel_left]
                  have hsm : s - (2 * n + 1) < M := by dsimp only [s, zLen] at hsLt ⊢; omega
                  simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hsm]
          · simp only [h1, h2, h3, show zLen ≤ k by omega, show 2 * zLen + 1 ≤ k by omega,
              decide_true, decide_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            let s := k - (2 * zLen + 1)
            have hsR : s < rLen := by dsimp only [s]; omega
            have hrLeR : rLen ≤ r.length := hrLen
            have hzS : 2 * n + 1 + s < z.length := by simp [z, pairWord_length, n]; omega
            change y.getD (z.length + 1 + (2 * n + 1 + s)) false = rt.getD s false
            rw [show y = pairWord z w from rfl, getD_pairWord]
            have hy1 : ¬ z.length + 1 + (2 * n + 1 + s) < z.length := by omega
            have hy2 : z.length + 1 + (2 * n + 1 + s) ≠ z.length := by omega
            have hy3 : z.length + 1 + (2 * n + 1 + s) < 2 * z.length + 1 := by omega
            simp only [hy1, hy2, hy3, ↓reduceIte, Nat.add_sub_cancel_left]
            change (pairWord x r).getD (2 * n + 1 + s) false = rt.getD s false
            rw [getD_pairWord]
            have hz1 : ¬ 2 * n + 1 + s < x.length := by dsimp only [n]; omega
            have hz2 : 2 * n + 1 + s ≠ x.length := by dsimp only [n]; omega
            have hz3 : ¬ 2 * n + 1 + s < 2 * x.length + 1 := by dsimp only [n]; omega
            simp only [hz1, hz2, hz3, ↓reduceIte,
              show 2 * n + 1 + s - (2 * x.length + 1) = s by dsimp only [n]; omega,
              rt, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hsR]
  -- Define `A1 := fun y => A0 (repackA0.eval y) ∈ InParityP` and `E(z) ↔ ∃ w ∈ {0,1}^{m(|z|)}, A1 (pairWord z w)`.
  let A1 : Lang := fun y => A0 (repackA0.eval y)
  have hA1 : InParityP A1 := inParityP_precomp_trans hA0 repackA0 (fun _ _ _ => rfl)
  let E : Lang := fun z => decide (0 < pairAccCount A1 m z)
  have hEin : ExistsOp InParityP E := ⟨A1, m, hA1, fun z => by simp [E]⟩
  -- Apply Valiant–Vazirani `existsOp_inParityP_subset_bpExpParityP` to `E` at error `e + 2`!
  obtain ⟨B1, rB, hB1, hErrB⟩ := existsOp_inParityP_subset_bpExpParityP hEin (e.add (PolyBound.const 2))
  let pairLenRA : PolyBound := (PolyBound.mk 2 1).add rA'
  let rB' : PolyBound := rB.comp pairLenRA
  let rTot : PolyBound := rA'.add rB'
  -- Transducer `repackB1` mapping `pairWord x (r ++ s)` to `pairWord (pairWord x r) (s.take rB(|pairWord x r|))`!
  let repackB1 : WordTrans :=
    let nE : NatExpr := .firstFalseIn (.const 0)
    let rAE : NatExpr := .poly rA' nE
    let zLenE : NatExpr := .add (.mul (.const 2) nE) (.add (.const 1) rAE)
    let sLenE : NatExpr := .poly rB zLenE
    { outBound := ((PolyBound.mk 2 1).add pairLenRA).add rB' |>.mul (PolyBound.const 2)
      outLenExpr := .add (.mul (.const 2) zLenE) (.add (.const 1) sLenE)
      outBit :=
        .letNat nE
          (.letNat (.add (.mul (.const 2) (.var 0)) (.add (.const 1) (.poly rA' (.var 0))))
            -- var 0 = zLen, var 1 = n, var 2 = k
            (.ite (.neg (.le (.var 0) (.var 2)))
              (.const true)
              (.ite (.eq (.var 2) (.var 0))
                (.const false)
                (.ite (.neg (.le (.add (.mul (.const 2) (.var 0)) (.const 1)) (.var 2)))
                  -- bit `s = var 2 - (var 0 + 1)` of `pairWord x r` = `in[s]`!
                  (.inBit (.sub (.var 2) (.add (.var 0) (.const 1))))
                  -- bit `t = var 2 - (2*zLen + 1)` of `s` = `in[zLen + t]`!
                  (.inBit (.add (.var 0) (.sub (.var 2) (.add (.mul (.const 2) (.var 0)) (.const 1))))))))) }
  have hRepackB1 : ∀ (x r s : Word),
      r.length = rA'.eval x.length →
      rB.eval (2 * x.length + 1 + rA'.eval x.length) ≤ s.length →
      repackB1.eval (pairWord x (r ++ s)) =
        pairWord (pairWord x r) (s.take (rB.eval (2 * x.length + 1 + rA'.eval x.length))) := by
    intro x r s hrEq hsLe
    let y := pairWord x (r ++ s)
    let n := x.length
    let RA := rA'.eval n
    let z := pairWord x r
    let zLen := 2 * n + 1 + RA
    let sLen := rB.eval zLen
    have hzLen : z.length = zLen := by simp [z, pairWord_length, n, hrEq, RA, zLen]
    have hffY : firstFalseIdx y = n := firstFalseIdx_pairWord x (r ++ s)
    have hny : n ≤ y.length := by simp [y, pairWord_length, n]; omega
    have hOutBnd : 2 * zLen + (1 + sLen) ≤ repackB1.outBound.eval y.length := by
      have h21 : (PolyBound.mk 2 1).eval y.length = 2 * (y.length + 1) := by simp [PolyBound.eval]
      have hzLe : zLen ≤ pairLenRA.eval y.length := by
        have h1 := PolyBound.eval_add_ge (PolyBound.mk 2 1) rA' y.length
        have hRAle : RA ≤ rA'.eval y.length := rA'.eval_mono hny
        dsimp only [pairLenRA, zLen] at h1 ⊢; omega
      have hsLeB : sLen ≤ rB'.eval y.length :=
        le_trans (rB.eval_mono hzLe) (rB.eval_comp_ge pairLenRA y.length)
      dsimp only [repackB1]
      rw [PolyBound.eval_mul_eq, PolyBound.eval_const]
      have h1 := PolyBound.eval_add_ge ((PolyBound.mk 2 1).add pairLenRA) rB' y.length
      have h2 := PolyBound.eval_add_ge (PolyBound.mk 2 1) pairLenRA y.length
      omega
    have hLenE : repackB1.outLenExpr.eval y [] [] = 2 * zLen + (1 + sLen) := by
      simp only [repackB1, NatExpr.eval, List.drop_zero, hffY]
      have hAssoc : 2 * n + (1 + RA) = zLen := by dsimp only [zLen]; omega
      rw [hAssoc]
    have hmin : min (repackB1.outBound.eval y.length) (repackB1.outLenExpr.eval y [] []) =
        2 * zLen + (1 + sLen) := by
      rw [hLenE, Nat.min_eq_right hOutBnd]
    unfold WordTrans.eval
    dsimp only
    change (List.ofFn fun k : Fin (min (repackB1.outBound.eval y.length)
        (repackB1.outLenExpr.eval y [] [])) => repackB1.outBit.eval y [] [k.val]) = _
    apply List.ext_getElem
    · rw [List.length_ofFn, hmin, pairWord_length, hzLen, List.length_take, Nat.min_eq_left hsLe]
      dsimp only [sLen, zLen, RA, n]; omega
    · intro k hk1 hk2
      rw [List.getElem_ofFn]
      have hkLt : k < 2 * zLen + (1 + sLen) := by rw [List.length_ofFn, hmin] at hk1; exact hk1
      have hgetP : (pairWord z (s.take sLen))[k]'hk2 = (pairWord z (s.take sLen)).getD k false := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2]; rfl
      rw [hgetP, getD_pairWord, hzLen]
      simp only [repackB1, WordProg.eval, NatExpr.eval, List.getD_cons_zero, List.getD_cons_succ,
        List.drop_zero, hffY]
      have hAssoc : 2 * n + (1 + RA) = zLen := by dsimp only [zLen]; omega
      rw [hAssoc]
      change (if (!decide (zLen ≤ k)) = true then true
        else if decide (k = zLen) = true then false
        else if (!decide (2 * zLen + 1 ≤ k)) = true then _ else _) = _
      by_cases h1 : k < zLen
      · simp [h1, show ¬ zLen ≤ k by omega]
      · by_cases h2 : k = zLen
        · subst h2; simp
        · by_cases h3 : k < 2 * zLen + 1
          · simp only [h1, h2, h3, show zLen ≤ k by omega, show ¬ 2 * zLen + 1 ≤ k by omega,
              decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
            let idx := k - (zLen + 1)
            have hidxLt : idx < zLen := by dsimp only [idx]; omega
            rw [show z = pairWord x r from rfl, getD_pairWord, getD_pairWord]
            by_cases hi1 : idx < n
            · simp [idx, n, hi1]
            · by_cases hi2 : idx = n
              · simp [idx, n, hi2]
              · by_cases hi3 : idx < 2 * n + 1
                · simp [idx, n, hi1, hi2, hi3]
                · simp only [idx, n, hi1, hi2, hi3, ↓reduceIte, List.getD_eq_getElem?_getD]
                  rw [List.getElem?_append_left (by rw [hrEq]; dsimp only [idx, zLen, RA, n] at hidxLt ⊢; omega)]
          · simp only [h1, h2, h3, show zLen ≤ k by omega, show 2 * zLen + 1 ≤ k by omega,
              decide_true, decide_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            let t := k - (2 * zLen + 1)
            have htLt : t < sLen := by dsimp only [t]; omega
            rw [getD_pairWord]
            have hy1 : ¬ zLen + (k - (2 * zLen + 1)) < x.length := by dsimp only [zLen, n]; omega
            have hy2 : zLen + (k - (2 * zLen + 1)) ≠ x.length := by dsimp only [zLen, n]; omega
            have hy3 : ¬ zLen + (k - (2 * zLen + 1)) < 2 * x.length + 1 := by dsimp only [zLen, n]; omega
            simp only [hy1, hy2, hy3, ↓reduceIte, List.getD_eq_getElem?_getD]
            have hsub : zLen + (k - (2 * zLen + 1)) - (2 * x.length + 1) = RA + t := by
              dsimp only [zLen, n, t]; omega
            rw [hsub, List.getElem?_append_right (by rw [hrEq]; dsimp only [RA, n]; omega), hrEq,
              Nat.add_sub_cancel_left, List.getElem?_take_of_lt htLt]
  let Bfinal : Lang := fun y => B1 (repackB1.eval y)
  have hBfinal : InParityP Bfinal := inParityP_precomp_trans hB1 repackB1 (fun _ _ _ => rfl)
  refine ⟨Bfinal, rTot, hBfinal, fun x => ?_⟩
  let n := x.length
  let M := m.eval n
  let RA := rA'.eval n
  let RT := rTot.eval n
  have hRTge : RA + rB'.eval n ≤ RT := PolyBound.eval_add_ge rA' rB' n
  let RB := RT - RA
  have hRT : RT = RA + RB := by dsimp only [RB]; omega
  let rALen := rA.eval (2 * n + 1 + M)
  have hrALe : rALen ≤ RA := by
    have h1 : 2 * n + 1 + M ≤ pairLenM.eval n := by
      have h2 := PolyBound.eval_add_ge (PolyBound.mk 2 1) m n
      have h21 : (PolyBound.mk 2 1).eval n = 2 * (n + 1) := by simp [PolyBound.eval]
      dsimp only [pairLenM, M] at h2 ⊢; omega
    exact le_trans (rA.eval_mono h1) (rA.eval_comp_ge pairLenM n)
  let sBLen := rB.eval (2 * n + 1 + RA)
  have hsBLe : sBLen ≤ RB := by
    have h1 : 2 * n + 1 + RA ≤ pairLenRA.eval n := by
      have h2 := PolyBound.eval_add_ge (PolyBound.mk 2 1) rA' n
      have h21 : (PolyBound.mk 2 1).eval n = 2 * (n + 1) := by simp [PolyBound.eval]
      dsimp only [pairLenRA, RA] at h2 ⊢; omega
    have h2 : sBLen ≤ rB'.eval n := le_trans (rB.eval_mono h1) (rB.eval_comp_ge pairLenRA n)
    dsimp only [RB]; omega
  -- Union bound over `w : Fin (2^M)`: `#{r : Fin (2^RA) | E (pairWord x r) ≠ L x} * 2^{e(n) + 2} ≤ 2^RA`!
  have hEBad : (Finset.univ.filter fun r : Fin (2 ^ RA) =>
      E (pairWord x (bitsOfFin RA r)) ≠ L x).card * 2 ^ (e.eval n + 2) ≤ 2 ^ RA := by
    have hSub : (Finset.univ.filter fun r : Fin (2 ^ RA) =>
        E (pairWord x (bitsOfFin RA r)) ≠ L x) ⊆
        Finset.univ.biUnion fun w : Fin (2 ^ M) =>
          Finset.univ.filter fun r : Fin (2 ^ RA) =>
            A0 (pairWord (pairWord x (bitsOfFin M w)) ((bitsOfFin RA r).take rALen)) ≠
              A (pairWord x (bitsOfFin M w)) := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      rw [Finset.mem_biUnion]
      by_contra hAllGood
      have hAgree : ∀ w : Fin (2 ^ M),
          A0 (pairWord (pairWord x (bitsOfFin M w)) ((bitsOfFin RA r).take rALen)) =
            A (pairWord x (bitsOfFin M w)) := fun w => by
        by_contra hne
        exact hAllGood ⟨w, Finset.mem_univ w, by simp [hne]⟩
      -- Deduce `E (pairWord x (bitsOfFin RA r)) = L x`!
      have hMleZ : M ≤ m.eval (pairWord x (bitsOfFin RA r)).length :=
        m.eval_mono (by simp [pairWord_length, n]; omega)
      have hEiff : E (pairWord x (bitsOfFin RA r)) = true ↔ L x = true := by
        rw [hL x]
        simp only [E, decide_eq_true_eq, pairAccCount, Finset.card_pos, Finset.Nonempty]
        constructor
        · rintro ⟨wBig, hwBig⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, A1] at hwBig
          rw [hRepackEval x (bitsOfFin RA r) (bitsOfFin _ wBig)
            (by rw [bitsOfFin_length]; exact hMleZ)
            (by rw [bitsOfFin_length]; exact hrALe)] at hwBig
          have htkLen : ((bitsOfFin (m.eval (pairWord x (bitsOfFin RA r)).length) wBig).take M).length = M := by
            rw [List.length_take, bitsOfFin_length, Nat.min_eq_left hMleZ]
          let wLow : Fin (2 ^ M) :=
            ⟨natOfBits ((bitsOfFin (m.eval (pairWord x (bitsOfFin RA r)).length) wBig).take M),
              lt_of_lt_of_eq (natOfBits_lt _) (congrArg (2 ^ ·) htkLen)⟩
          have hwLowBits : bitsOfFin M wLow =
              (bitsOfFin (m.eval (pairWord x (bitsOfFin RA r)).length) wBig).take M := by
            have h1 := bitsOfFin_natOfBits ((bitsOfFin (m.eval (pairWord x (bitsOfFin RA r)).length) wBig).take M)
            apply List.ext_getElem
            · rw [bitsOfFin_length, htkLen]
            · intro i hi1 hi2
              have hiM : i < M := by rwa [bitsOfFin_length] at hi1
              have hL : (bitsOfFin M wLow)[i]'hi1 = wLow.val.testBit i := by simp [bitsOfFin]
              have hR := congrArg (fun l => l[i]?) h1
              rw [bitsOfFin_getElem? _ _ (by omega)] at hR
              rw [List.getElem?_eq_getElem hi2] at hR
              exact hL.trans (Option.some.inj hR)
          rw [← hwLowBits, hAgree wLow] at hwBig
          exact ⟨wLow, by simpa [M] using hwBig⟩
        · rintro ⟨w, hw⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
          let wBig : Fin (2 ^ m.eval (pairWord x (bitsOfFin RA r)).length) :=
            ⟨w.val, lt_of_lt_of_le w.isLt (Nat.pow_le_pow_right (by decide) hMleZ)⟩
          have htk : (bitsOfFin (m.eval (pairWord x (bitsOfFin RA r)).length) wBig).take M =
              bitsOfFin M w := by
            apply List.ext_getElem
            · rw [List.length_take, bitsOfFin_length, bitsOfFin_length, Nat.min_eq_left hMleZ]
            · intro i hi1 _
              simp only [List.getElem_take, bitsOfFin, List.getElem_ofFn, wBig]
          refine ⟨wBig, ?_⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, A1]
          rw [hRepackEval x (bitsOfFin RA r) (bitsOfFin _ wBig)
            (by rw [bitsOfFin_length]; exact hMleZ)
            (by rw [bitsOfFin_length]; exact hrALe), htk, hAgree w]
          exact hw
      exact hr (Bool.eq_iff_iff.mpr hEiff)
    have hUnion := le_trans (Finset.card_le_card hSub) Finset.card_biUnion_le
    have hEachW : ∀ w : Fin (2 ^ M),
        (Finset.univ.filter fun r : Fin (2 ^ RA) =>
          A0 (pairWord (pairWord x (bitsOfFin M w)) ((bitsOfFin RA r).take rALen)) ≠
            A (pairWord x (bitsOfFin M w))).card * 2 ^ (M + (e.eval n + 2)) ≤ 2 ^ RA := by
      intro w
      let yw := pairWord x (bitsOfFin M w)
      have hywLen : yw.length = 2 * n + 1 + M := by simp [yw, pairWord_length, n]
      have hInner := hErrA yw
      have heGe : M + (e.eval n + 2) ≤ eInner.eval yw.length := by
        have h1 := PolyBound.eval_add_ge m (e.add (PolyBound.const 2)) yw.length
        have h2 := PolyBound.eval_add_ge e (PolyBound.const 2) yw.length
        rw [PolyBound.eval_const] at h2
        have hM1 : M ≤ m.eval yw.length := m.eval_mono (by omega)
        have he1 : e.eval n ≤ e.eval yw.length := e.eval_mono (by omega)
        dsimp only [eInner] at h1 ⊢; omega
      have hWin := card_filter_subwindow 0 rALen RA (by omega)
        (fun rp => decide (A0 (pairWord yw rp) ≠ A yw))
      have hEq1 : (Finset.univ.filter fun r : Fin (2 ^ RA) =>
          A0 (pairWord yw ((bitsOfFin RA r).take rALen)) ≠ A yw) =
          (Finset.univ.filter fun r : Fin (2 ^ RA) =>
            decide (A0 (pairWord yw (((bitsOfFin RA r).drop 0).take rALen)) ≠ A yw) = true) := by
        ext r; simp
      have hEq2 : (Finset.univ.filter fun u : Fin (2 ^ rALen) =>
          decide (A0 (pairWord yw (bitsOfFin rALen u)) ≠ A yw) = true).card *
          2 ^ (M + (e.eval n + 2)) ≤ 2 ^ rALen := by
        have hEqU : (Finset.univ.filter fun u : Fin (2 ^ rALen) =>
            decide (A0 (pairWord yw (bitsOfFin rALen u)) ≠ A yw) = true).card =
            (Finset.univ.filter fun u : Fin (2 ^ rA.eval yw.length) =>
              A0 (pairWord yw (bitsOfFin (rA.eval yw.length) u)) ≠ A yw).card := by
          have hEqL : rALen = rA.eval yw.length := by simp [rALen, hywLen]
          have hGen : ∀ (a b : Nat) (hab : a = b),
              (Finset.univ.filter fun u : Fin (2 ^ a) =>
                decide (A0 (pairWord yw (bitsOfFin a u)) ≠ A yw) = true).card =
              (Finset.univ.filter fun u : Fin (2 ^ b) =>
                A0 (pairWord yw (bitsOfFin b u)) ≠ A yw).card := by
            rintro a _ rfl; congr 1; ext u; simp
          exact hGen _ _ hEqL
        rw [hEqU]
        calc (Finset.univ.filter fun u : Fin (2 ^ rA.eval yw.length) =>
              A0 (pairWord yw (bitsOfFin (rA.eval yw.length) u)) ≠ A yw).card *
              2 ^ (M + (e.eval n + 2))
            ≤ (Finset.univ.filter fun u : Fin (2 ^ rA.eval yw.length) =>
              A0 (pairWord yw (bitsOfFin (rA.eval yw.length) u)) ≠ A yw).card *
              2 ^ eInner.eval yw.length :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) heGe)
          _ ≤ 2 ^ rA.eval yw.length := hInner
          _ = 2 ^ rALen := by simp [rALen, hywLen]
      rw [hEq1]
      have hScaled : (Finset.univ.filter fun r : Fin (2 ^ RA) =>
          decide (A0 (pairWord yw (((bitsOfFin RA r).drop 0).take rALen)) ≠ A yw) = true).card *
          2 ^ (M + (e.eval n + 2)) * 2 ^ rALen ≤ 2 ^ RA * 2 ^ rALen := by
        calc (Finset.univ.filter fun r : Fin (2 ^ RA) =>
              decide (A0 (pairWord yw (((bitsOfFin RA r).drop 0).take rALen)) ≠ A yw) = true).card *
              2 ^ (M + (e.eval n + 2)) * 2 ^ rALen
            = ((Finset.univ.filter fun r : Fin (2 ^ RA) =>
                decide (A0 (pairWord yw (((bitsOfFin RA r).drop 0).take rALen)) ≠ A yw) = true).card *
                2 ^ rALen) * 2 ^ (M + (e.eval n + 2)) := by ring
          _ = ((Finset.univ.filter fun u : Fin (2 ^ rALen) =>
                decide (A0 (pairWord yw (bitsOfFin rALen u)) ≠ A yw) = true).card * 2 ^ RA) *
                2 ^ (M + (e.eval n + 2)) := by rw [hWin]
          _ = ((Finset.univ.filter fun u : Fin (2 ^ rALen) =>
                decide (A0 (pairWord yw (bitsOfFin rALen u)) ≠ A yw) = true).card *
                2 ^ (M + (e.eval n + 2))) * 2 ^ RA := by ring
          _ ≤ 2 ^ rALen * 2 ^ RA := Nat.mul_le_mul_right _ hEq2
          _ = 2 ^ RA * 2 ^ rALen := Nat.mul_comm _ _
      exact Nat.le_of_mul_le_mul_right hScaled (Nat.two_pow_pos rALen)
    have hMulSum : (Finset.univ.filter fun r : Fin (2 ^ RA) =>
        E (pairWord x (bitsOfFin RA r)) ≠ L x).card * 2 ^ (M + (e.eval n + 2)) ≤
        2 ^ M * 2 ^ RA := by
      calc (Finset.univ.filter fun r : Fin (2 ^ RA) =>
            E (pairWord x (bitsOfFin RA r)) ≠ L x).card * 2 ^ (M + (e.eval n + 2))
          ≤ (∑ w : Fin (2 ^ M), (Finset.univ.filter fun r : Fin (2 ^ RA) =>
              A0 (pairWord (pairWord x (bitsOfFin M w)) ((bitsOfFin RA r).take rALen)) ≠
                A (pairWord x (bitsOfFin M w))).card) * 2 ^ (M + (e.eval n + 2)) :=
              Nat.mul_le_mul_right _ hUnion
        _ = ∑ w : Fin (2 ^ M), (Finset.univ.filter fun r : Fin (2 ^ RA) =>
              A0 (pairWord (pairWord x (bitsOfFin M w)) ((bitsOfFin RA r).take rALen)) ≠
                A (pairWord x (bitsOfFin M w))).card * 2 ^ (M + (e.eval n + 2)) := Finset.sum_mul _ _ _
        _ ≤ ∑ _ : Fin (2 ^ M), 2 ^ RA := Finset.sum_le_sum fun w _ => hEachW w
        _ = 2 ^ M * 2 ^ RA := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [pow_add] at hMulSum
    have hComm : (Finset.univ.filter fun r : Fin (2 ^ RA) =>
        E (pairWord x (bitsOfFin RA r)) ≠ L x).card * (2 ^ M * 2 ^ (e.eval n + 2)) =
        2 ^ M * ((Finset.univ.filter fun r : Fin (2 ^ RA) =>
          E (pairWord x (bitsOfFin RA r)) ≠ L x).card * 2 ^ (e.eval n + 2)) := by ring
    rw [hComm] at hMulSum
    exact Nat.le_of_mul_le_mul_left hMulSum (Nat.two_pow_pos M)
  -- For each fixed `r`, bound the bad-`s` count by `2^RB / 2^{e(n) + 2}`:
  have hBBad : ∀ r : Fin (2 ^ RA),
      (Finset.univ.filter fun s : Fin (2 ^ RB) =>
        B1 (pairWord (pairWord x (bitsOfFin RA r)) ((bitsOfFin RB s).take sBLen)) ≠
          E (pairWord x (bitsOfFin RA r))).card * 2 ^ (e.eval n + 2) ≤ 2 ^ RB := by
    intro r
    let zr := pairWord x (bitsOfFin RA r)
    have hzrLen : zr.length = 2 * n + 1 + RA := by simp [zr, pairWord_length, n]
    have hInner := hErrB zr
    have heGe : e.eval n + 2 ≤ (e.add (PolyBound.const 2)).eval zr.length := by
      have h1 := PolyBound.eval_add_ge e (PolyBound.const 2) zr.length
      rw [PolyBound.eval_const] at h1
      have h2 := e.eval_mono (show n ≤ zr.length by omega)
      omega
    have hWin := card_filter_subwindow 0 sBLen RB (by omega)
      (fun sp => decide (B1 (pairWord zr sp) ≠ E zr))
    have hEq1 : (Finset.univ.filter fun s : Fin (2 ^ RB) =>
        B1 (pairWord zr ((bitsOfFin RB s).take sBLen)) ≠ E zr) =
        (Finset.univ.filter fun s : Fin (2 ^ RB) =>
          decide (B1 (pairWord zr (((bitsOfFin RB s).drop 0).take sBLen)) ≠ E zr) = true) := by
      ext s; simp
    have hEq2 : (Finset.univ.filter fun u : Fin (2 ^ sBLen) =>
        decide (B1 (pairWord zr (bitsOfFin sBLen u)) ≠ E zr) = true).card *
        2 ^ (e.eval n + 2) ≤ 2 ^ sBLen := by
      have hEqU : (Finset.univ.filter fun u : Fin (2 ^ sBLen) =>
          decide (B1 (pairWord zr (bitsOfFin sBLen u)) ≠ E zr) = true).card =
          (Finset.univ.filter fun u : Fin (2 ^ rB.eval zr.length) =>
            B1 (pairWord zr (bitsOfFin (rB.eval zr.length) u)) ≠ E zr).card := by
        have hEqL : sBLen = rB.eval zr.length := by simp [sBLen, hzrLen]
        have hGen : ∀ (a b : Nat) (hab : a = b),
            (Finset.univ.filter fun u : Fin (2 ^ a) =>
              decide (B1 (pairWord zr (bitsOfFin a u)) ≠ E zr) = true).card =
            (Finset.univ.filter fun u : Fin (2 ^ b) =>
              B1 (pairWord zr (bitsOfFin b u)) ≠ E zr).card := by
          rintro a _ rfl; congr 1; ext u; simp
        exact hGen _ _ hEqL
      rw [hEqU]
      calc (Finset.univ.filter fun u : Fin (2 ^ rB.eval zr.length) =>
            B1 (pairWord zr (bitsOfFin (rB.eval zr.length) u)) ≠ E zr).card * 2 ^ (e.eval n + 2)
          ≤ (Finset.univ.filter fun u : Fin (2 ^ rB.eval zr.length) =>
            B1 (pairWord zr (bitsOfFin (rB.eval zr.length) u)) ≠ E zr).card *
            2 ^ (e.add (PolyBound.const 2)).eval zr.length :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) heGe)
        _ ≤ 2 ^ rB.eval zr.length := hInner
        _ = 2 ^ sBLen := by simp [sBLen, hzrLen]
    rw [hEq1]
    have hScaled : (Finset.univ.filter fun s : Fin (2 ^ RB) =>
        decide (B1 (pairWord zr (((bitsOfFin RB s).drop 0).take sBLen)) ≠ E zr) = true).card *
        2 ^ (e.eval n + 2) * 2 ^ sBLen ≤ 2 ^ RB * 2 ^ sBLen := by
      calc (Finset.univ.filter fun s : Fin (2 ^ RB) =>
            decide (B1 (pairWord zr (((bitsOfFin RB s).drop 0).take sBLen)) ≠ E zr) = true).card *
            2 ^ (e.eval n + 2) * 2 ^ sBLen
          = ((Finset.univ.filter fun s : Fin (2 ^ RB) =>
              decide (B1 (pairWord zr (((bitsOfFin RB s).drop 0).take sBLen)) ≠ E zr) = true).card *
              2 ^ sBLen) * 2 ^ (e.eval n + 2) := by ring
        _ = ((Finset.univ.filter fun u : Fin (2 ^ sBLen) =>
              decide (B1 (pairWord zr (bitsOfFin sBLen u)) ≠ E zr) = true).card * 2 ^ RB) *
              2 ^ (e.eval n + 2) := by rw [hWin]
        _ = ((Finset.univ.filter fun u : Fin (2 ^ sBLen) =>
              decide (B1 (pairWord zr (bitsOfFin sBLen u)) ≠ E zr) = true).card *
              2 ^ (e.eval n + 2)) * 2 ^ RB := by ring
        _ ≤ 2 ^ sBLen * 2 ^ RB := Nat.mul_le_mul_right _ hEq2
        _ = 2 ^ RB * 2 ^ sBLen := Nat.mul_comm _ _
    exact Nat.le_of_mul_le_mul_right hScaled (Nat.two_pow_pos sBLen)
  -- Combine `(r, s)` errors!
  let eRS : Fin (2 ^ RT) ≃ Fin (2 ^ RA) × Fin (2 ^ RB) :=
    (Equiv.cast (congrArg (fun k => Fin (2 ^ k)) hRT)).trans (splitFinEquiv RA RB)
  have hCardTot : (Finset.univ.filter fun rs : Fin (2 ^ RT) =>
      Bfinal (pairWord x (bitsOfFin RT rs)) ≠ L x).card ≤
      (Finset.univ.filter fun r : Fin (2 ^ RA) => E (pairWord x (bitsOfFin RA r)) ≠ L x).card * 2 ^ RB +
      ∑ r : Fin (2 ^ RA), (Finset.univ.filter fun s : Fin (2 ^ RB) =>
        B1 (pairWord (pairWord x (bitsOfFin RA r)) ((bitsOfFin RB s).take sBLen)) ≠
          E (pairWord x (bitsOfFin RA r))).card := by
    have hbij : (Finset.univ.filter fun rs : Fin (2 ^ RT) =>
        Bfinal (pairWord x (bitsOfFin RT rs)) ≠ L x).card =
        ∑ r : Fin (2 ^ RA), (Finset.univ.filter fun s : Fin (2 ^ RB) =>
          B1 (pairWord (pairWord x (bitsOfFin RA r)) ((bitsOfFin RB s).take sBLen)) ≠ L x).card := by
      have h1 : (Finset.univ.filter fun rs : Fin (2 ^ RT) =>
          Bfinal (pairWord x (bitsOfFin RT rs)) ≠ L x).card =
          (Finset.univ.filter fun p : Fin (2 ^ RA) × Fin (2 ^ RB) =>
            B1 (pairWord (pairWord x (bitsOfFin RA p.1)) ((bitsOfFin RB p.2).take sBLen)) ≠ L x).card := by
        refine Finset.card_bij (fun rs _ => eRS rs) (fun rs hrs => ?_)
          (fun _ _ _ _ he => eRS.injective he) (fun p hp => ⟨eRS.symm p, ?_, eRS.apply_symm_apply p⟩)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bfinal] at hrs ⊢
          have hbits : bitsOfFin RT rs = bitsOfFin RA (eRS rs).1 ++ bitsOfFin RB (eRS rs).2 := by
            have hSymm : ∀ p : Fin (2 ^ RA) × Fin (2 ^ RB),
                bitsOfFin RT (eRS.symm p) = bitsOfFin RA p.1 ++ bitsOfFin RB p.2 := fun p => by
              dsimp only [eRS]
              rw [Equiv.symm_trans_apply, bitsOfFin_equiv_cast_symm hRT, bitsOfFin_splitFinEquiv_symm]
            have h1 := hSymm (eRS rs)
            rwa [eRS.symm_apply_apply] at h1
          rw [hbits, hRepackB1 x _ _ (bitsOfFin_length _ _) (by rw [bitsOfFin_length]; exact hsBLe)] at hrs
          exact hrs
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bfinal] at hp ⊢
          have hbits : bitsOfFin RT (eRS.symm p) = bitsOfFin RA p.1 ++ bitsOfFin RB p.2 := by
            dsimp only [eRS]
            rw [Equiv.symm_trans_apply, bitsOfFin_equiv_cast_symm hRT, bitsOfFin_splitFinEquiv_symm]
          rw [hbits, hRepackB1 x _ _ (bitsOfFin_length _ _) (by rw [bitsOfFin_length]; exact hsBLe)]
          exact hp
      rw [h1, Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ => (Finset.card_filter _ _).symm
    rw [hbij]
    have hSumSplit : (Finset.univ.filter fun r : Fin (2 ^ RA) =>
        E (pairWord x (bitsOfFin RA r)) ≠ L x).card * 2 ^ RB =
        ∑ r : Fin (2 ^ RA), if E (pairWord x (bitsOfFin RA r)) ≠ L x then 2 ^ RB else 0 := by
      rw [Finset.card_filter, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => by split_ifs <;> simp
    rw [hSumSplit, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun r _ => ?_
    by_cases hEr : E (pairWord x (bitsOfFin RA r)) ≠ L x
    · have hif : (if E (pairWord x (bitsOfFin RA r)) ≠ L x then 2 ^ RB else 0) = 2 ^ RB := by
        simp [hEr]
      rw [hif]
      have hle : (Finset.univ.filter fun s : Fin (2 ^ RB) =>
          B1 (pairWord (pairWord x (bitsOfFin RA r)) ((bitsOfFin RB s).take sBLen)) ≠ L x).card ≤ 2 ^ RB := by
        have := Finset.card_filter_le (s := (Finset.univ : Finset (Fin (2 ^ RB))))
          (p := fun s => B1 (pairWord (pairWord x (bitsOfFin RA r)) ((bitsOfFin RB s).take sBLen)) ≠ L x)
        simpa [Fintype.card_fin] using this
      omega
    · have hif : (if E (pairWord x (bitsOfFin RA r)) ≠ L x then 2 ^ RB else 0) = 0 := by
        simp [hEr]
      rw [hif, Nat.zero_add]
      have hEq : E (pairWord x (bitsOfFin RA r)) = L x := by
        by_contra hne; exact hEr hne
      rw [hEq]
  have hMul4 : (Finset.univ.filter fun rs : Fin (2 ^ RT) =>
      Bfinal (pairWord x (bitsOfFin RT rs)) ≠ L x).card * 2 ^ (e.eval n + 2) ≤ 2 * 2 ^ RT := by
    have h1 := Nat.mul_le_mul_right (2 ^ (e.eval n + 2)) hCardTot
    rw [Nat.add_mul, Finset.sum_mul] at h1
    have hTerm1 : (Finset.univ.filter fun r : Fin (2 ^ RA) =>
        E (pairWord x (bitsOfFin RA r)) ≠ L x).card * 2 ^ RB * 2 ^ (e.eval n + 2) ≤ 2 ^ RT := by
      calc (Finset.univ.filter fun r : Fin (2 ^ RA) =>
            E (pairWord x (bitsOfFin RA r)) ≠ L x).card * 2 ^ RB * 2 ^ (e.eval n + 2)
          = ((Finset.univ.filter fun r : Fin (2 ^ RA) =>
              E (pairWord x (bitsOfFin RA r)) ≠ L x).card * 2 ^ (e.eval n + 2)) * 2 ^ RB := by ring
        _ ≤ 2 ^ RA * 2 ^ RB := Nat.mul_le_mul_right _ hEBad
        _ = 2 ^ RT := by rw [hRT, pow_add]
    have hTerm2 : (∑ r : Fin (2 ^ RA), (Finset.univ.filter fun s : Fin (2 ^ RB) =>
        B1 (pairWord (pairWord x (bitsOfFin RA r)) ((bitsOfFin RB s).take sBLen)) ≠
          E (pairWord x (bitsOfFin RA r))).card * 2 ^ (e.eval n + 2)) ≤ 2 ^ RT := by
      calc (∑ r : Fin (2 ^ RA), (Finset.univ.filter fun s : Fin (2 ^ RB) =>
            B1 (pairWord (pairWord x (bitsOfFin RA r)) ((bitsOfFin RB s).take sBLen)) ≠
              E (pairWord x (bitsOfFin RA r))).card * 2 ^ (e.eval n + 2))
          ≤ ∑ _ : Fin (2 ^ RA), 2 ^ RB := Finset.sum_le_sum fun r _ => hBBad r
        _ = 2 ^ RA * 2 ^ RB := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        _ = 2 ^ RT := by rw [hRT, pow_add]
    omega
  have h2pow : 2 ^ (e.eval n + 2) = 4 * 2 ^ e.eval n := by rw [pow_add]; ring
  rw [h2pow] at hMul4
  have hFinal : (Finset.univ.filter fun rs : Fin (2 ^ RT) =>
      Bfinal (pairWord x (bitsOfFin RT rs)) ≠ L x).card * 2 ^ e.eval n ≤ 2 ^ RT := by
    have h4 : 4 * ((Finset.univ.filter fun rs : Fin (2 ^ RT) =>
        Bfinal (pairWord x (bitsOfFin RT rs)) ≠ L x).card * 2 ^ e.eval n) ≤ 2 * 2 ^ RT := by
      linarith [show (Finset.univ.filter fun rs : Fin (2 ^ RT) =>
          Bfinal (pairWord x (bitsOfFin RT rs)) ≠ L x).card * (4 * 2 ^ e.eval n) =
        4 * ((Finset.univ.filter fun rs : Fin (2 ^ RT) =>
          Bfinal (pairWord x (bitsOfFin RT rs)) ≠ L x).card * 2 ^ e.eval n) by ring]
    omega
  exact hFinal

/-- Every level `Σ_k^P` of the Polynomial Hierarchy lies in `BP_{exp} · ⊕P` (Valiant–Vazirani +
Toda 1991). -/
theorem phLevel_subset_bpExpParityP : ∀ (k : Nat) (L : Lang), InPHLevel k L → BPExpOp InParityP L
  | 0, _, h => inParityP_subset_bpExpParityP (inP_subset_inParityP h)
  | k + 1, L, h => by
      have hStep : ExistsOp (BPExpOp InParityP) L :=
        existsOp_mono (fun A hA => by
          have h1 := phLevel_subset_bpExpParityP k (complLang A) hA
          have h2 := bpExpOp_compl_closed (𝒞 := InParityP) (fun _ hC => inParityP_compl_closed hC) h1
          simpa using h2) L h
      exact existsOp_bpExpParityP_subset_bpExpParityP hStep

/-- **Valiant–Vazirani / Toda First Half (`PH ⊆ BP_{exp} · ⊕P`):**
Every language in the Polynomial Hierarchy lies in `BP_{exp} · ⊕P`. -/
theorem ph_subset_bpExpParityP {L : Lang} (h : InPH L) : BPExpOp InParityP L := by
  obtain ⟨k, hk⟩ := h
  exact phLevel_subset_bpExpParityP k L hk

end PNP.AW93TodaToranPHCollapseCore
