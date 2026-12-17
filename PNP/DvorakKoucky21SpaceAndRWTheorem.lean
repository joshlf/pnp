/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import PNP.DvorakKoucky21CardModelCore
import PNP.DvorakKoucky21BarringtonSimTheorem
import PNP.DvorakKoucky21TMSimAndEncodingsTheorem
import PNP.CF91A5CommutatorAndSafeStorageCore
/-!
# Dvořák–Koucký (STACS 2021): `O(log n)-SP = BP-size(poly)` and Space TM Simulation
Formalizes Theorems 8 and 9 of Pavel Dvořák and Michal Koucký, *"Barrington Plays Cards:
The Complexity of Card-Based Protocols"*, *STACS 2021*, LIPIcs Vol. 187, Art. 26, pp. 26:1–26:17
(`doi:10.4230/LIPIcs.STACS.2021.26`, `arXiv:2010.08445v1`):
1. **Theorem 9 (`O(log n)-SP = BP-size(poly)`):**
   Exact equivalence between read-only `O(log n)`-auxiliary-card oblivious protocols and
   polynomial-size layered branching programs (`InLogSP L ↔ InBPSizePoly L`).
2. **Theorem 8 (`SPACE(s) ⊆ O(s + log n)-SP` and `O(s)-SP`):**
   Clocked off-line two-tape Turing machine simulation (`SpaceTM`) compiled to read-only `CardProg`
   using the repaired `[DK21-E4]` `SEL(c, b', b)` polarity, yielding both explicit non-asymptotic
   bounds (`theorem8_tm_to_cardProto`), time-parameterized `InCardSPTime` (`theorem8_space_subset_sp_time`),
   and polynomial-length `InCardSP` (`theorem8_spacetime_subset_sp`).
-/
set_option autoImplicit false
namespace PNP.DvorakKoucky21SpaceAndRWTheorem
open PNP.DvorakKoucky21CardModelCore PNP.DvorakKoucky21BarringtonSimTheorem
open PNP.DvorakKoucky21TMSimAndEncodingsTheorem PNP.CF91A5CommutatorAndSafeStorageCore

/-! ## Section 1: Theorem 9 (`O(log n)-SP = BP-size(poly)`) -/
/-- Sequential evaluation lemma when the first `CardProg` preserves input vector `x`. -/
theorem evalCardProg_append_ro {n R : ℕ} (p₁ p₂ : List (CardOp n R)) (x : Fin n → Bool)
    (r : Fin R → Bool) (h1 : (evalCardProg p₁ (x, r)).1 = x) :
    evalCardProg (p₁ ++ p₂) (x, r) = evalCardProg p₂ (x, (evalCardProg p₁ (x, r)).2) := by
  rw [evalCardProg_append, show evalCardProg p₁ (x, r) = (x, (evalCardProg p₁ (x, r)).2) from Prod.ext h1 rfl]
/-- Evaluates predicate `pred : Fin m → Bool` on `w`-bit register slice `[off, off + w)`, storing in `outR`. -/
def progEvalPredBits {n R : ℕ} (m off w : ℕ) (hw : off + w ≤ R) (outR eqR tmp : Fin R)
    (pred : Fin m → Bool) : List (CardOp n R) :=
  .const outR false :: flatRange m fun u hu =>
    progEqConstBits eqR tmp off w hw (fun k => bitOfNat u k.val) ++
      [.const tmp (pred ⟨u, hu⟩), .sel outR eqR tmp outR]
/-- Exact evaluation, read-only status, and length bound of `progEvalPredBits`. -/
theorem progEvalPredBits_spec {n R : ℕ} (m off w : ℕ) (hw : off + w ≤ R) (outR eqR tmp : Fin R)
    (pred : Fin m → Bool) (hd : outR ≠ eqR ∧ outR ≠ tmp ∧ eqR ≠ tmp)
    (ho : (outR.val < off ∨ off + w ≤ outR.val) ∧ (eqR.val < off ∨ off + w ≤ eqR.val) ∧
      (tmp.val < off ∨ off + w ≤ tmp.val))
    (hm2 : m ≤ 2 ^ w) (x : Fin n → Bool) (regs : Fin R → Bool) (v : Fin m)
    (hv : ∀ k : Fin w, regs ⟨off + k.val, by omega⟩ = bitOfNat v.val k.val) :
    (progEvalPredBits (n := n) m off w hw outR eqR tmp pred).length ≤ 1 + m * (2 * w + 3) ∧
    (progEvalPredBits (n := n) m off w hw outR eqR tmp pred).all CardOp.isReadOnly = true ∧
    (evalCardProg (progEvalPredBits m off w hw outR eqR tmp pred) (x, regs)).1 = x ∧
    (evalCardProg (progEvalPredBits m off w hw outR eqR tmp pred) (x, regs)).2 outR = pred v := by
  have hro : (progEvalPredBits (n := n) m off w hw outR eqR tmp pred).all CardOp.isReadOnly = true := by
    simp only [progEvalPredBits, List.all_cons, CardOp.isReadOnly, Bool.true_and]
    refine flatRange_all _ m _ fun _ _ => ?_
    simp only [List.all_append, List.all_cons, List.all_nil, CardOp.isReadOnly, Bool.and_true]
    exact (progEqConstBits_spec eqR tmp off w hw _ hd.2.2 ho.2.1 ho.2.2 x regs).2.1
  have hlen : (progEvalPredBits (n := n) m off w hw outR eqR tmp pred).length ≤ 1 + m * (2 * w + 3) := by
    have h1 := flatRange_length_le (2 * w + 3) m (fun u hu =>
      progEqConstBits (n := n) eqR tmp off w hw (fun k => bitOfNat u k.val) ++
        [.const tmp (pred ⟨u, hu⟩), .sel outR eqR tmp outR]) fun u _ => by
      have := (progEqConstBits_spec (n := n) eqR tmp off w hw (fun k => bitOfNat u k.val)
        hd.2.2 ho.2.1 ho.2.2 x regs).1
      simp only [List.length_append, List.length_cons, List.length_nil]; omega
    simp only [progEvalPredBits, List.length_cons]; omega
  let stepP (k : ℕ) (hk : k ≤ m) : List (CardOp n R) := CardOp.const outR false :: flatRange k fun u hu =>
    progEqConstBits eqR tmp off w hw (fun j => bitOfNat u j.val) ++
      [.const tmp (pred ⟨u, by omega⟩), .sel outR eqR tmp outR]
  have hgen : ∀ (k : ℕ) (hk : k ≤ m), (evalCardProg (stepP k hk) (x, regs)).1 = x ∧
      (evalCardProg (stepP k hk) (x, regs)).2 outR = (if v.val < k then pred v else false) ∧
      (∀ j : Fin w, (evalCardProg (stepP k hk) (x, regs)).2 ⟨off + j.val, by omega⟩ = bitOfNat v.val j.val) := by
    intro k; induction k with
    | zero =>
      intro _; exact ⟨rfl, by simp [stepP, flatRange, evalCardProg, evalCardOp], fun j => by
        have hj : (⟨off + j.val, by omega⟩ : Fin R) ≠ outR := Fin.ne_of_val_ne (by dsimp; omega)
        simp [stepP, flatRange, evalCardProg, evalCardOp, hj, hv j]⟩
    | succ k ih =>
      intro hk; obtain ⟨ihX, ihO, ihC⟩ := ih (by omega)
      rw [show stepP (k + 1) hk = stepP k (by omega) ++
        (progEqConstBits eqR tmp off w hw (fun j => bitOfNat k j.val) ++
         [.const tmp (pred ⟨k, hk⟩), .sel outR eqR tmp outR]) from rfl, evalCardProg_append_ro _ _ _ _ ihX]
      set rM := (evalCardProg (stepP k (by omega)) (x, regs)).2
      have heq := progEqConstBits_spec (n := n) eqR tmp off w hw (fun j => bitOfNat k j.val)
        hd.2.2 ho.2.1 ho.2.2 x rM
      have heqIff : (∀ j : Fin w, rM ⟨off + j.val, by omega⟩ = bitOfNat k j.val) ↔ v.val = k := by
        simpa [ihC] using eq_iff_bitOfNat_eq (lt_of_lt_of_le v.isLt hm2) (by omega : k < 2 ^ w)
      rw [evalCardProg_append_ro _ _ _ _ heq.2.2.1]
      refine ⟨rfl, ?_, fun j => by
        have h1 : (⟨off + j.val, by omega⟩ : Fin R) ≠ outR := Fin.ne_of_val_ne (by dsimp; omega)
        have h2 : (⟨off + j.val, by omega⟩ : Fin R) ≠ eqR := Fin.ne_of_val_ne (by dsimp; omega)
        have h3 : (⟨off + j.val, by omega⟩ : Fin R) ≠ tmp := Fin.ne_of_val_ne (by dsimp; omega)
        simp only [evalCardProg, evalCardOp, h1, h3, ↓reduceIte]; exact (heq.2.2.2.2 _ h2 h3).trans (ihC j)⟩
      simp only [evalCardProg, evalCardOp, ↓reduceIte, hd.2.2, hd.2.1, heq.2.2.2.1, decide_eq_decide.mpr heqIff,
        heq.2.2.2.2 outR hd.1 hd.2.1, ihO]
      by_cases hvk : v.val = k
      · simp [selBool, hvk, show (⟨k, hk⟩ : Fin m) = v from Fin.ext hvk.symm]
      · simp [selBool, hvk, show v.val < k + 1 ↔ v.val < k by omega]
  have hfin := hgen m (Nat.le_refl m)
  exact ⟨hlen, hro, hfin.1, by simpa [progEvalPredBits, stepP, v.isLt] using hfin.2.1⟩
/-- Complexity class `O(log n)-SP`: read-only committed-secure oblivious protocols using
`C * Nat.clog 2 (n + 2)` auxiliary cards and polynomial length. -/
def InLogSP (L : BoolLang) : Prop := ∃ C : ℕ, InCardSP (fun n => C * Nat.clog 2 (n + 2)) L
/-- Compiles one transition-table branch for `(u, branchBit)` in `LayeredBP`. -/
private def bpEdgeMatch {n R : ℕ} (bw : ℕ) (hR : 2 * bw + 4 ≤ R) (uVal nxtVal : ℕ) (branchBit : Bool) :
    List (CardOp n R) :=
  let varR : Fin R := ⟨2 * bw, by omega⟩; let eqR : Fin R := ⟨2 * bw + 1, by omega⟩
  let tmpR : Fin R := ⟨2 * bw + 2, by omega⟩
  progEqConstBits eqR tmpR 0 bw (by omega) (fun k => bitOfNat uVal k.val) ++
    [.const tmpR false, .sel eqR varR (if branchBit then eqR else tmpR) (if branchBit then tmpR else eqR)] ++
    progCondConstBits bw bw (by omega) eqR tmpR (fun k => bitOfNat nxtVal k.val)
/-- Simulates one layer of `LayeredBP n w` in `CardProg` (`cur` at `[0, bw)`, `nxt` at `[bw, 2*bw)`). -/
def bpLayerProg {n w R : ℕ} (B : LayeredBP n w) (idx : Fin B.len) (bw : ℕ) (hR : 2 * bw + 4 ≤ R) :
    List (CardOp n R) :=
  .readInp (B.var idx).val (B.var idx).isLt ⟨2 * bw, by omega⟩ ::
    (flatRange w fun u hu =>
      bpEdgeMatch bw hR u (B.edge0 idx ⟨u, hu⟩).val false ++
      bpEdgeMatch bw hR u (B.edge1 idx ⟨u, hu⟩).val true) ++
    progCopyBits bw 0 bw (by omega) (by omega) (Or.inr (by omega))
/-- Full read-only `CardProg` simulating `LayeredBP n w` on `R ≥ 2 * bw + 4` registers, outputting `2*bw+3`. -/
def bpSimProg {n w R : ℕ} (B : LayeredBP n w) (bw : ℕ) (hR : 2 * bw + 4 ≤ R) : List (CardOp n R) :=
  let eqR : Fin R := ⟨2 * bw + 1, by omega⟩; let tmpR : Fin R := ⟨2 * bw + 2, by omega⟩
  let outR : Fin R := ⟨2 * bw + 3, by omega⟩
  progConstBits 0 bw (by omega) (fun k => bitOfNat B.start.val k.val) ++
    (flatRange B.len fun i hi => bpLayerProg B ⟨i, hi⟩ bw hR) ++
    progEvalPredBits w 0 bw (by omega) outR eqR tmpR B.accept
private theorem bpEdgeMatch_spec {n R : ℕ} (bw : ℕ) (hR : 2 * bw + 4 ≤ R) (uVal nxtVal : ℕ) (b : Bool)
    (hu2 : uVal < 2 ^ bw) (x : Fin n → Bool) (r0 : Fin R → Bool) (u₀ : ℕ) (hu₀2 : u₀ < 2 ^ bw)
    (hcur : ∀ k : Fin bw, r0 ⟨k.val, by omega⟩ = bitOfNat u₀ k.val) :
    (bpEdgeMatch (n := n) bw hR uVal nxtVal b).length ≤ 4 * bw + 3 ∧
    (bpEdgeMatch (n := n) bw hR uVal nxtVal b).all CardOp.isReadOnly = true ∧
    (evalCardProg (bpEdgeMatch bw hR uVal nxtVal b) (x, r0)).1 = x ∧
    (evalCardProg (bpEdgeMatch bw hR uVal nxtVal b) (x, r0)).2 ⟨2 * bw, by omega⟩ = r0 ⟨2 * bw, by omega⟩ ∧
    (∀ k : Fin bw, (evalCardProg (bpEdgeMatch bw hR uVal nxtVal b) (x, r0)).2 ⟨k.val, by omega⟩ =
      bitOfNat u₀ k.val) ∧
    (∀ k : Fin bw, (evalCardProg (bpEdgeMatch bw hR uVal nxtVal b) (x, r0)).2 ⟨bw + k.val, by omega⟩ =
      if uVal = u₀ ∧ r0 ⟨2 * bw, by omega⟩ = b then bitOfNat nxtVal k.val else r0 ⟨bw + k.val, by omega⟩) := by
  let varR : Fin R := ⟨2 * bw, by omega⟩; let eqR : Fin R := ⟨2 * bw + 1, by omega⟩
  let tmpR : Fin R := ⟨2 * bw + 2, by omega⟩
  have hneq : eqR ≠ tmpR ∧ varR ≠ eqR ∧ varR ≠ tmpR :=
    ⟨Fin.ne_of_val_ne (by dsimp [eqR, tmpR]; omega), Fin.ne_of_val_ne (by dsimp [varR, eqR]; omega),
     Fin.ne_of_val_ne (by dsimp [varR, tmpR]; omega)⟩
  have h1 := progEqConstBits_spec (n := n) eqR tmpR 0 bw (by omega) (fun k => bitOfNat uVal k.val)
    hneq.1 (Or.inr (by dsimp [eqR]; omega)) (Or.inr (by dsimp [tmpR]; omega)) x r0
  have hc := progCondConstBits_spec (n := n) bw bw (by omega) eqR tmpR (fun k => bitOfNat nxtVal k.val)
    hneq.1 (Or.inr (by dsimp [eqR]; omega)) (Or.inr (by dsimp [tmpR]; omega)) x
  let pEq := progEqConstBits (n := n) eqR tmpR 0 bw (by omega) (fun k => bitOfNat uVal k.val)
  let pMid : List (CardOp n R) := [.const tmpR false, .sel eqR varR (if b then eqR else tmpR) (if b then tmpR else eqR)]
  let pCond := progCondConstBits (n := n) bw bw (by omega) eqR tmpR (fun k => bitOfNat nxtVal k.val)
  have hro : (bpEdgeMatch (n := n) bw hR uVal nxtVal b).all CardOp.isReadOnly = true := by
    change ((pEq ++ pMid) ++ pCond).all CardOp.isReadOnly = true
    simp only [pEq, pMid, pCond, List.all_append, List.all_cons, List.all_nil, CardOp.isReadOnly, Bool.and_true,
      h1.2.1, (hc r0).2.1]
  have hlen : (bpEdgeMatch (n := n) bw hR uVal nxtVal b).length ≤ 4 * bw + 3 := by
    change ((pEq ++ pMid) ++ pCond).length ≤ 4 * bw + 3
    have := h1.1; have := (hc r0).1; simp only [pEq, pMid, pCond, List.length_append, List.length_cons, List.length_nil]
    omega
  set st1 := evalCardProg pEq (x, r0); set st2 := evalCardProg pMid st1
  have hst2x : st2.1 = x := by simp [st2, pMid, evalCardProg, evalCardOp, h1.2.2.1]
  have heqIff : (∀ k : Fin bw, r0 ⟨0 + k.val, by omega⟩ = bitOfNat uVal k.val) ↔ uVal = u₀ := by
    simpa [hcur, eq_comm] using eq_iff_bitOfNat_eq hu₀2 hu2
  have hst2_eq : st2.2 eqR = decide (uVal = u₀ ∧ r0 varR = b) := by
    have h1a : st1.2 eqR = decide (uVal = u₀) := h1.2.2.2.1.trans (decide_eq_decide.mpr heqIff)
    have h1v : st1.2 varR = r0 varR := h1.2.2.2.2 varR hneq.2.1 hneq.2.2
    simp only [st2, pMid, evalCardProg, evalCardOp, ↓reduceIte, hneq.2.2, h1v]
    cases b <;> cases hr : r0 varR <;> by_cases hu : uVal = u₀ <;> simp [selBool, hneq.1, h1a, hu]
  have hst2_oth : ∀ r : Fin R, r ≠ eqR → r ≠ tmpR → st2.2 r = r0 r := fun r hre hrt => by
    simp only [st2, pMid, evalCardProg, evalCardOp, hre, hrt, ↓reduceIte]; exact h1.2.2.2.2 r hre hrt
  have hfull : evalCardProg (bpEdgeMatch bw hR uVal nxtVal b) (x, r0) = evalCardProg pCond (x, st2.2) := by
    change evalCardProg ((pEq ++ pMid) ++ pCond) (x, r0) = _
    rw [evalCardProg_append, evalCardProg_append]; exact congrArg (evalCardProg pCond) (Prod.ext hst2x rfl)
  refine ⟨hlen, hro, by rw [hfull]; exact (hc st2.2).2.2.1, ?_, fun k => ?_, fun k => ?_⟩
  · rw [hfull, (hc st2.2).2.2.2 varR hneq.2.2]
    simp only [show ¬(bw ≤ varR.val ∧ varR.val < bw + bw) by dsimp [varR]; omega, ↓reduceDIte]
    exact hst2_oth varR hneq.2.1 hneq.2.2
  · rw [hfull, (hc st2.2).2.2.2 ⟨k.val, by omega⟩ (Fin.ne_of_val_ne (by dsimp [tmpR]; omega))]
    simp only [show ¬(bw ≤ k.val ∧ k.val < bw + bw) by omega, ↓reduceDIte]
    exact (hst2_oth _ (Fin.ne_of_val_ne (by dsimp [eqR]; omega))
      (Fin.ne_of_val_ne (by dsimp [tmpR]; omega))).trans (hcur k)
  · rw [hfull, (hc st2.2).2.2.2 ⟨bw + k.val, by omega⟩ (Fin.ne_of_val_ne (by dsimp [tmpR]; omega))]
    simp only [show bw ≤ bw + k.val ∧ bw + k.val < bw + bw by omega, hst2_eq, Nat.add_sub_cancel_left]
    rw [hst2_oth _ (Fin.ne_of_val_ne (by dsimp [eqR]; omega)) (Fin.ne_of_val_ne (by dsimp [tmpR]; omega))]
    by_cases hcond : uVal = u₀ ∧ r0 varR = b <;> simp [varR, hcond, selBool]
private theorem bpLayerProg_spec {n w R : ℕ} (B : LayeredBP n w) (idx : Fin B.len) (bw : ℕ) (hR : 2 * bw + 4 ≤ R)
    (hw2 : w ≤ 2 ^ bw) (x : Fin n → Bool) (regs : Fin R → Bool) (u₀ : Fin w)
    (hu₀ : ∀ k : Fin bw, regs ⟨k.val, by omega⟩ = bitOfNat u₀.val k.val) :
    (bpLayerProg B idx bw hR).length ≤ 1 + w * (8 * bw + 6) + bw ∧
    (bpLayerProg B idx bw hR).all CardOp.isReadOnly = true ∧
    (evalCardProg (bpLayerProg B idx bw hR) (x, regs)).1 = x ∧
    (∀ k : Fin bw, (evalCardProg (bpLayerProg B idx bw hR) (x, regs)).2 ⟨k.val, by omega⟩ =
      bitOfNat (if x (B.var idx) then B.edge1 idx u₀ else B.edge0 idx u₀).val k.val) := by
  let varR : Fin R := ⟨2 * bw, by omega⟩; let u1 := if x (B.var idx) then B.edge1 idx u₀ else B.edge0 idx u₀
  have hro : (bpLayerProg B idx bw hR).all CardOp.isReadOnly = true := by
    simp only [bpLayerProg, List.all_append, List.all_cons, CardOp.isReadOnly, Bool.true_and, Bool.and_eq_true]
    refine ⟨flatRange_all _ w _ fun u hu => ?_,
      (progCopyBits_spec bw 0 bw (by omega) (by omega) (Or.inr (by omega)) x regs).2.1⟩
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨(bpEdgeMatch_spec bw hR u _ false (by omega) x regs u₀.val (by omega) hu₀).2.1,
      (bpEdgeMatch_spec bw hR u _ true (by omega) x regs u₀.val (by omega) hu₀).2.1⟩
  have hlen : (bpLayerProg B idx bw hR).length ≤ 1 + w * (8 * bw + 6) + bw := by
    have hf := flatRange_length_le (8 * bw + 6) w (fun u hu =>
      bpEdgeMatch (n := n) bw hR u (B.edge0 idx ⟨u, hu⟩).val false ++
      bpEdgeMatch bw hR u (B.edge1 idx ⟨u, hu⟩).val true) fun u hu => by
      have h0 := (bpEdgeMatch_spec (n := n) bw hR u (B.edge0 idx ⟨u, hu⟩).val false
        (by omega) x regs u₀.val (by omega) hu₀).1
      have h1 := (bpEdgeMatch_spec (n := n) bw hR u (B.edge1 idx ⟨u, hu⟩).val true
        (by omega) x regs u₀.val (by omega) hu₀).1
      rw [List.length_append]; omega
    have hc := (progCopyBits_spec (n := n) bw 0 bw (by omega) (by omega) (Or.inr (by omega)) x regs).1
    simp only [bpLayerProg, List.length_append, List.length_cons]; omega
  let pref (m : ℕ) (hm : m ≤ w) : List (CardOp n R) :=
    .readInp (B.var idx).val (B.var idx).isLt varR :: flatRange m fun u hu =>
      bpEdgeMatch bw hR u (B.edge0 idx ⟨u, by omega⟩).val false ++
      bpEdgeMatch bw hR u (B.edge1 idx ⟨u, by omega⟩).val true
  have hloop : ∀ (m : ℕ) (hm : m ≤ w),
      let st := evalCardProg (pref m hm) (x, regs)
      st.1 = x ∧ st.2 varR = x (B.var idx) ∧ (∀ k : Fin bw, st.2 ⟨k.val, by omega⟩ = bitOfNat u₀.val k.val) ∧
      (u₀.val < m → ∀ k : Fin bw, st.2 ⟨bw + k.val, by omega⟩ = bitOfNat u1.val k.val) := by
    intro m; induction m with
    | zero =>
      intro _; refine ⟨rfl, by simp [pref, flatRange, evalCardProg, evalCardOp], fun k => by
        have hk : (⟨k.val, by omega⟩ : Fin R) ≠ varR := Fin.ne_of_val_ne (by dsimp [varR]; omega)
        simp [pref, flatRange, evalCardProg, evalCardOp, hk, hu₀ k],
        fun h => absurd h (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro hm; obtain ⟨ihX, ihV, ihC, ihN⟩ := ih (by omega)
      dsimp only
      rw [show pref (m + 1) hm = pref m (by omega) ++
        (bpEdgeMatch bw hR m (B.edge0 idx ⟨m, hm⟩).val false ++
         bpEdgeMatch bw hR m (B.edge1 idx ⟨m, hm⟩).val true) from rfl, evalCardProg_append]
      set stP := evalCardProg (pref m (by omega)) (x, regs)
      have hPe : stP = (x, stP.2) := Prod.ext ihX rfl
      rw [hPe, evalCardProg_append]
      have h0 := bpEdgeMatch_spec (n := n) bw hR m (B.edge0 idx ⟨m, hm⟩).val false
        (by omega) x stP.2 u₀.val (by omega) ihC
      set st0 := evalCardProg (bpEdgeMatch bw hR m (B.edge0 idx ⟨m, hm⟩).val false) (x, stP.2)
      have h0e : st0 = (x, st0.2) := Prod.ext h0.2.2.1 rfl
      rw [h0e]
      have h1 := bpEdgeMatch_spec (n := n) bw hR m (B.edge1 idx ⟨m, hm⟩).val true
        (by omega) x st0.2 u₀.val (by omega) h0.2.2.2.2.1
      refine ⟨h1.2.2.1, h1.2.2.2.1.trans (h0.2.2.2.1.trans ihV), h1.2.2.2.2.1, fun hlt k => ?_⟩
      rw [h1.2.2.2.2.2 k, h0.2.2.2.1, h0.2.2.2.2.2 k, ihV]
      by_cases hmu : m = u₀.val
      · cases hb : x (B.var idx) <;> simp [u1, hmu, hb]
      · simp only [hmu, false_and, ↓reduceIte]; exact ihN (by omega) k
  have hfin := hloop w (Nat.le_refl w)
  have hcp := progCopyBits_spec (n := n) (R := R) bw 0 bw (by omega) (by omega) (Or.inr (by omega)) x
  refine ⟨hlen, hro, evalCardProg_ro_fst _ hro _, fun k => ?_⟩
  change (evalCardProg (pref w (Nat.le_refl w) ++ progCopyBits bw 0 bw (by omega) (by omega) (Or.inr (by omega)))
    (x, regs)).2 ⟨k.val, by omega⟩ = _
  rw [evalCardProg_append]
  have hPe : evalCardProg (pref w (Nat.le_refl w)) (x, regs) =
      (x, (evalCardProg (pref w (Nat.le_refl w)) (x, regs)).2) := Prod.ext hfin.1 rfl
  rw [hPe, (hcp (evalCardProg (pref w (Nat.le_refl w)) (x, regs)).2).2.2]
  simpa [show 0 ≤ k.val ∧ k.val < 0 + bw by omega] using hfin.2.2.2 u₀.isLt k
/-- **Theorem 9 (`O(log n)-SP = BP-size(poly)`):** Read-only `O(log n)`-auxiliary-card oblivious
protocols compute precisely the languages with polynomial-size branching programs. -/
theorem theorem9_log_sp_eq_bp_poly (L : BoolLang) : InLogSP L ↔ InBPSizePoly L := by
  constructor
  · rintro ⟨C, c, hc, proto, hlen, hcomp, _, hro, hsched, hwo⟩
    refine ⟨fun n => 2 * (2 * c + 1) ^ (2 * (C * Nat.clog 2 (n + 2))), fun n =>
      if hn : 1 ≤ n then protocolToLayeredBP hc hn (proto n) (Classical.choose (hsched n))
      else ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, ⟨0, Nat.mul_pos (by decide) (Nat.pow_pos (by omega))⟩,
        fun _ => L n fun i => False.elim (hn (Nat.succ_le_of_lt i.pos))⟩,
      fun n => Nat.mul_pos (by decide) (Nat.pow_pos (by omega)),
      polyBounded_mono (polyBounded_const_mul 2 (polyBounded_const_pow_clog2 (2 * c + 1) (2 * C) 0))
        fun n => by simp [Nat.mul_assoc],
      polyBounded_mono (polyBounded_mul hlen polyBounded_id) fun n => by
        by_cases hn : 1 ≤ n <;> simp [hn, protocolToLayeredBP],
      fun n x => ?_⟩
    by_cases hn : 1 ≤ n
    · simp only [hn, ↓reduceDIte]
      exact theorem7_protocolToLayeredBP_eval hc hn (proto n) (L n) (hcomp n) (hro n) (hwo n) _
        (Classical.choose_spec (hsched n)) x
    · have hn0 : n = 0 := by omega
      subst hn0; simp only [Nat.not_le.mpr (by decide : 0 < 1), ↓reduceDIte, LayeredBP.eval, LayeredBP.evalRange]
      congr 1; funext i; exact Fin.elim0 i
  · rintro ⟨w, B, _, hwpoly, hlenpoly, heval⟩
    obtain ⟨a, b, hab⟩ := clog2_polyBounded_le w hwpoly
    let C : ℕ := 2 * a + 2 * b + 12
    have hlog1 : ∀ n, 1 ≤ Nat.clog 2 (n + 2) := fun n => Nat.clog_pos (by decide) (by omega)
    let bw (n : ℕ) := Nat.clog 2 (w n + 2); let R (n : ℕ) := C * Nat.clog 2 (n + 2) - 8
    have hmul : ∀ n, 12 ≤ C * Nat.clog 2 (n + 2) := fun n => by have := hlog1 n; dsimp only [C]; nlinarith
    have hRge : ∀ n, 2 * bw n + 4 ≤ R n := fun n => by
      have := hab n; have := hlog1 n; have := hmul n
      have h1 : 2 * bw n + 12 ≤ C * Nat.clog 2 (n + 2) := by dsimp only [C, bw]; nlinarith
      dsimp only [R]; omega
    have hRslot : ∀ n, 2 * R n + 16 = 2 * (C * Nat.clog 2 (n + 2)) := fun n => by
      have := hmul n; dsimp only [R]; omega
    have hprog_eval : ∀ n x, (evalCardProg (bpSimProg (B n) (bw n) (hRge n)) (x, fun _ => true)).2
        ⟨2 * bw n + 3, by have := hRge n; omega⟩ = L n x := fun n x => by
      have hw2 : w n ≤ 2 ^ bw n := le_trans (by omega : w n ≤ w n + 2) (Nat.le_pow_clog (by decide) _)
      let layers (k : ℕ) (hk : k ≤ (B n).len) : List (CardOp n (R n)) :=
        progConstBits 0 (bw n) (by have := hRge n; omega) (fun j => bitOfNat (B n).start.val j.val) ++
          flatRange k fun i hi => bpLayerProg (B n) ⟨i, by omega⟩ (bw n) (hRge n)
      have hrun : ∀ (k : ℕ) (hk : k ≤ (B n).len), (evalCardProg (layers k hk) (x, fun _ => true)).1 = x ∧
          (∀ j : Fin (bw n), (evalCardProg (layers k hk) (x, fun _ => true)).2 ⟨j.val, by have := hRge n; omega⟩ =
            bitOfNat ((B n).evalRange 0 k (by omega) (B n).start x).val j.val) := by
        intro k; induction k with
        | zero =>
          intro _
          have hi := progConstBits_spec (n := n) (R := R n) 0 (bw n) (by have := hRge n; omega)
            (fun j => bitOfNat (B n).start.val j.val) x (fun _ => true)
          rw [show layers 0 (Nat.zero_le _) = progConstBits 0 (bw n) (by have := hRge n; omega)
            (fun j => bitOfNat (B n).start.val j.val) from by simp [layers, flatRange], hi.2.2]
          exact ⟨rfl, fun j => by simp [LayeredBP.evalRange, j.isLt]⟩
        | succ k ih =>
          intro hk; obtain ⟨ihx, ihc⟩ := ih (by omega)
          rw [show layers (k + 1) hk = layers k (by omega) ++ bpLayerProg (B n) ⟨k, hk⟩ (bw n) (hRge n) from by
            simp [layers, flatRange, List.append_assoc], evalCardProg_append]
          set stK := evalCardProg (layers k (by omega)) (x, fun _ => true)
          have hKe : stK = (x, stK.2) := Prod.ext ihx rfl
          rw [hKe]
          have hlay := bpLayerProg_spec (B n) ⟨k, hk⟩ (bw n) (hRge n) hw2 x stK.2
            ((B n).evalRange 0 k (by omega) (B n).start x) ihc
          refine ⟨hlay.2.2.1, fun j => ?_⟩
          rw [hlay.2.2.2 j, (B n).evalRange_add 0 k 1 (by omega) (B n).start x]; simp [LayeredBP.evalRange]
      obtain ⟨hxL, hcurL⟩ := hrun (B n).len (Nat.le_refl _)
      have hR' := hRge n
      let eqR : Fin (R n) := ⟨2 * bw n + 1, by omega⟩; let tmpR : Fin (R n) := ⟨2 * bw n + 2, by omega⟩
      let outR : Fin (R n) := ⟨2 * bw n + 3, by omega⟩
      have hacc := progEvalPredBits_spec (n := n) (w n) 0 (bw n) (by omega) outR eqR tmpR (B n).accept
        ⟨Fin.ne_of_val_ne (by dsimp [outR, eqR]; omega), Fin.ne_of_val_ne (by dsimp [outR, tmpR]; omega),
         Fin.ne_of_val_ne (by dsimp [eqR, tmpR]; omega)⟩
        ⟨Or.inr (by dsimp [outR]; omega), Or.inr (by dsimp [eqR]; omega), Or.inr (by dsimp [tmpR]; omega)⟩
        hw2 x (evalCardProg (layers (B n).len (Nat.le_refl _)) (x, fun _ => true)).2
        ((B n).evalRange 0 (B n).len (by omega) (B n).start x) (fun j => by simpa using hcurL j)
      rw [show bpSimProg (B n) (bw n) (hRge n) = layers (B n).len (le_refl _) ++
        progEvalPredBits (w n) 0 (bw n) (by omega) outR eqR tmpR (B n).accept from rfl,
        evalCardProg_append_ro _ _ _ _ hxL]
      exact hacc.2.2.2.trans (heval n x)
    let r0 (n : ℕ) : Fin (R n) → Bool := fun k => bitOfNat (B n).start.val k.val
    have hprog_ro : ∀ n, (bpSimProg (B n) (bw n) (hRge n)).all CardOp.isReadOnly = true := fun n => by
      have hw2 : w n ≤ 2 ^ bw n := le_trans (by omega : w n ≤ w n + 2) (Nat.le_pow_clog (by decide) _)
      have hR' := hRge n
      let eqR : Fin (R n) := ⟨2 * bw n + 1, by omega⟩; let tmpR : Fin (R n) := ⟨2 * bw n + 2, by omega⟩
      let outR : Fin (R n) := ⟨2 * bw n + 3, by omega⟩
      simp only [bpSimProg, List.all_append, Bool.and_eq_true]
      exact ⟨⟨(progConstBits_spec (n := n) 0 (bw n) (by omega)
          (fun k => bitOfNat (B n).start.val k.val) (fun _ => false) (r0 n)).2.1,
        flatRange_all _ _ _ fun i hi => (bpLayerProg_spec (B n) ⟨i, hi⟩ (bw n) (hRge n) hw2 (fun _ => false)
          (r0 n) (B n).start (fun _ => rfl)).2.1⟩,
        (progEvalPredBits_spec (w n) 0 (bw n) (by omega) outR eqR tmpR (B n).accept
          ⟨Fin.ne_of_val_ne (by dsimp [outR, eqR]; omega), Fin.ne_of_val_ne (by dsimp [outR, tmpR]; omega),
           Fin.ne_of_val_ne (by dsimp [eqR, tmpR]; omega)⟩
          ⟨Or.inr (by dsimp [outR]; omega), Or.inr (by dsimp [eqR]; omega), Or.inr (by dsimp [tmpR]; omega)⟩
          hw2 (fun _ => false) (r0 n) (B n).start (fun k => by simp [r0])).2.1⟩
    have hprog_len : PolyBounded (fun n => 100 * (bpSimProg (B n) (bw n) (hRge n)).length) := by
      have hbwP : PolyBounded bw := polyBounded_mono (polyBounded_add (polyBounded_const_mul a polyBounded_clog2_add)
        (polyBounded_const b)) hab
      have hBnd : PolyBounded (fun n => 100 * (bw n + (B n).len * (1 + w n * (8 * bw n + 6) + bw n) +
          (1 + w n * (2 * bw n + 3)))) :=
        polyBounded_const_mul 100 (polyBounded_add (polyBounded_add hbwP (polyBounded_mul hlenpoly
          (polyBounded_add (polyBounded_add (polyBounded_const 1) (polyBounded_mul hwpoly
            (polyBounded_add (polyBounded_const_mul 8 hbwP) (polyBounded_const 6)))) hbwP)))
          (polyBounded_add (polyBounded_const 1) (polyBounded_mul hwpoly
            (polyBounded_add (polyBounded_const_mul 2 hbwP) (polyBounded_const 3)))))
      refine polyBounded_mono hBnd fun n => Nat.mul_le_mul_left 100 ?_
      have hw2 : w n ≤ 2 ^ bw n := le_trans (by omega : w n ≤ w n + 2) (Nat.le_pow_clog (by decide) _)
      have hR' := hRge n
      have h1 := (progConstBits_spec (n := n) 0 (bw n) (by omega)
        (fun k => bitOfNat (B n).start.val k.val) (fun _ => false) (r0 n)).1
      have h2 := flatRange_length_le (1 + w n * (8 * bw n + 6) + bw n) (B n).len
        (fun i hi => bpLayerProg (B n) ⟨i, hi⟩ (bw n) (hRge n)) fun i hi =>
          (bpLayerProg_spec (B n) ⟨i, hi⟩ (bw n) (hRge n) hw2 (fun _ => false) (r0 n)
            (B n).start (fun _ => rfl)).1
      let eqR : Fin (R n) := ⟨2 * bw n + 1, by omega⟩; let tmpR : Fin (R n) := ⟨2 * bw n + 2, by omega⟩
      let outR : Fin (R n) := ⟨2 * bw n + 3, by omega⟩
      have h3 := (progEvalPredBits_spec (n := n) (w n) 0 (bw n) (by omega) outR eqR tmpR (B n).accept
        ⟨Fin.ne_of_val_ne (by dsimp [outR, eqR]; omega), Fin.ne_of_val_ne (by dsimp [outR, tmpR]; omega),
         Fin.ne_of_val_ne (by dsimp [eqR, tmpR]; omega)⟩
        ⟨Or.inr (by dsimp [outR]; omega), Or.inr (by dsimp [eqR]; omega), Or.inr (by dsimp [tmpR]; omega)⟩
        hw2 (fun _ => false) (r0 n) (B n).start (fun k => by simp [r0])).1
      dsimp only [eqR, tmpR, outR] at h3; simp only [bpSimProg, List.length_append]; omega
    let proto (n : ℕ) := castWorkProto (hRslot n)
      (cardProgToProtocol (bpSimProg (B n) (bw n) (hRge n)) (fun _ => true)
        ⟨2 * bw n + 3, by have := hRge n; omega⟩)
    have hsp : ∀ n, (proto n).steps ≤ 100 * (bpSimProg (B n) (bw n) (hRge n)).length ∧
        Computes (proto n) (encodeInput2CardC (le_refl 2)) (L n) ∧
        CommittedSecure (proto n) (encodeInput2CardC (le_refl 2)) ∧
        IsReadOnly (proto n) (encodeInput2CardC (le_refl 2)) ∧
        InputScheduleOblivious (proto n) (encodeInput2CardC (le_refl 2)) ∧
        WorkOutputOnly (proto n) := fun n => by
      have hro := cardProgToProtocol_ro_spec _ (hprog_ro n) (fun _ => true)
        ⟨2 * bw n + 3, by have := hRge n; omega⟩ (L n) (hprog_eval n)
      have hc := castWorkProto_spec (hRslot n)
        (cardProgToProtocol (bpSimProg (B n) (bw n) (hRge n)) (fun _ => true)
          ⟨2 * bw n + 3, by have := hRge n; omega⟩) encodeInput2Card (L n)
      have henc : encodeInput2CardC (m := n) (le_refl 2) = encodeInput2Card := funext encodeInput2CardC_two
      rw [henc]
      exact ⟨hc.1.symm ▸ hro.1, hc.2.1.mpr hro.2.1, hc.2.2.1.mpr hro.2.2.1, hc.2.2.2.1.mpr hro.2.2.2.1,
        hc.2.2.2.2.1.mpr hro.2.2.2.2.1, hc.2.2.2.2.2.1.mpr hro.2.2.2.2.2⟩
    exact ⟨C, 2, le_refl 2, proto, polyBounded_mono hprog_len fun n => (hsp n).1,
      fun n => (hsp n).2.1, fun n => (hsp n).2.2.1, fun n => (hsp n).2.2.2.1,
      fun n => (hsp n).2.2.2.2.1, fun n => (hsp n).2.2.2.2.2⟩

/-! ## Section 2: Theorem 8 (`SPACE(s) ⊆ O(s + log n)-SP` and `O(s)-SP`) -/
/-- Head movement direction for a two-tape off-line Turing machine. -/
inductive HeadDir where
  | left | stay | right
deriving DecidableEq, Repr
/-- First encoding bit of a `HeadDir`. -/
def HeadDir.bit0 : HeadDir → Bool | .left => false | .stay => false | .right => true
/-- Second encoding bit of a `HeadDir`. -/
def HeadDir.bit1 : HeadDir → Bool | .left => false | .stay => true | .right => false
/-- Clamped head movement on a finite tape of length `m`. -/
def moveHead {m : ℕ} (pos : Fin m) (d : HeadDir) : Fin m :=
  match d with
  | .left => ⟨pos.val - 1, by omega⟩
  | .stay => pos
  | .right => ⟨min (pos.val + 1) (m - 1), by have := pos.isLt; omega⟩
/-- Deterministic two-tape (read-only input with end-marker, read-write binary work tape) Turing machine. -/
structure SpaceTM where
  -- Number of states (positive), initial state, acceptance predicate, and transition table.
  states : ℕ
  states_pos : 0 < states
  initState : Fin states
  accept : Fin states → Bool
  trans : Fin states → Option Bool → Bool → Fin states × Bool × HeadDir × HeadDir
/-- Instantaneous configuration of `SpaceTM` on length-`n` input and `S`-cell binary work tape. -/
structure TMConfig (n S : ℕ) (M : SpaceTM) where
  -- Control state, input head (`n` denotes end-of-input marker), work head, and binary work tape.
  state : Fin M.states
  inHead : Fin (n + 1)
  workHead : Fin S
  tape : Fin S → Bool
/-- Initial configuration of `M` on length-`n` input and `S ≥ 1` blank (`false`) work cells. -/
def tmInitConfig (n S : ℕ) (hS : 1 ≤ S) (M : SpaceTM) : TMConfig n S M :=
  ⟨M.initState, ⟨0, Nat.zero_lt_succ n⟩, ⟨0, hS⟩, fun _ => false⟩
/-- Symbol seen by the input head (`some (x p)` for `p < n`, `none` at end-marker `p = n`). -/
def tmReadInput {n : ℕ} (x : Fin n → Bool) (p : Fin (n + 1)) : Option Bool :=
  if h : p.val < n then some (x ⟨p.val, h⟩) else none
/-- One transition step of `SpaceTM` `M` on input `x`. -/
def tmStep {n S : ℕ} (M : SpaceTM) (x : Fin n → Bool) (cfg : TMConfig n S M) : TMConfig n S M :=
  let res := M.trans cfg.state (tmReadInput x cfg.inHead) (cfg.tape cfg.workHead)
  ⟨res.1, moveHead cfg.inHead res.2.2.1, moveHead cfg.workHead res.2.2.2,
    fun j => if j = cfg.workHead then res.2.1 else cfg.tape j⟩
/-- Iterates `tmStep` for `t` steps from configuration `cfg`. -/
def tmExec {n S : ℕ} (M : SpaceTM) (x : Fin n → Bool) (cfg : TMConfig n S M) : ℕ → TMConfig n S M
  | 0 => cfg
  | t + 1 => tmStep M x (tmExec M x cfg t)
/-- Boolean decision output of `M` after `t` steps on length-`n` input `x` with `S ≥ 1` work cells. -/
def tmDecides {n S : ℕ} (hS : 1 ≤ S) (M : SpaceTM) (t : ℕ) (x : Fin n → Bool) : Bool :=
  M.accept (tmExec M x (tmInitConfig n S hS M) t).state
/-- Language class `SPACE-TIME(s, t)` decided by a `SpaceTM` using `s n ≥ 1` cells and `t n` steps. -/
def InSpaceTime (s t : ℕ → ℕ) (L : BoolLang) : Prop :=
  ∃ (M : SpaceTM) (hS : ∀ n, 1 ≤ s n), ∀ n x, tmDecides (hS n) M (t n) x = L n x
/-- Time-parameterized read-only secure card protocol class `s-SP[T]` (generalizing `InCardSP` to
arbitrary step bound `T` when `s` is superlogarithmic). -/
def InCardSPTime (s T : ℕ → ℕ) (L : BoolLang) : Prop :=
  ∃ c : ℕ, ∃ hc : 2 ≤ c, ∃ (proto : ∀ n, ObliviousProtocol c (2 * n) (2 * s n)),
    (∀ n, (proto n).steps ≤ T n) ∧ (∀ n, Computes (proto n) (encodeInput2CardC hc) (L n)) ∧
    (∀ n, CommittedSecure (proto n) (encodeInput2CardC hc)) ∧
    (∀ n, IsReadOnly (proto n) (encodeInput2CardC hc)) ∧
    (∀ n, InputScheduleOblivious (proto n) (encodeInput2CardC hc)) ∧ (∀ n, WorkOutputOnly (proto n))
/-- For `S ≥ 1`, `Nat.clog 2 (S + 1) ≤ S`. -/
theorem clog2_succ_le {S : ℕ} (hS : 1 ≤ S) : Nat.clog 2 (S + 1) ≤ S := by
  have hpow : ∀ k : ℕ, 1 ≤ k → k + 1 ≤ 2 ^ k := by
    intro k; induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro _
      by_cases hk : k = 0
      · subst hk; decide
      · have := ih (by omega); have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide); rw [Nat.pow_succ]; omega
  exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (hpow S hS)
/-- Two-op gadget updating `acc := acc && decide (regs r = b)` using scratch `tmp`. -/
def progAndEqBit {n R : ℕ} (acc tmp r : Fin R) (b : Bool) : List (CardOp n R) :=
  [.const tmp false, .sel acc r (if b then acc else tmp) (if b then tmp else acc)]
/-- Exact evaluation of `progAndEqBit`. -/
theorem progAndEqBit_spec {n R : ℕ} (acc tmp r : Fin R) (b : Bool) (hat : acc ≠ tmp) (hrt : r ≠ tmp)
    (x : Fin n → Bool) (regs : Fin R → Bool) :
    (progAndEqBit (n := n) acc tmp r b).length = 2 ∧
    (progAndEqBit (n := n) acc tmp r b).all CardOp.isReadOnly = true ∧
    (evalCardProg (progAndEqBit acc tmp r b) (x, regs)).1 = x ∧
    (evalCardProg (progAndEqBit acc tmp r b) (x, regs)).2 acc = (regs acc && decide (regs r = b)) ∧
    (∀ j : Fin R, j ≠ acc → j ≠ tmp → (evalCardProg (progAndEqBit acc tmp r b) (x, regs)).2 j = regs j) := by
  refine ⟨rfl, rfl, rfl, ?_, fun j hja hjt => by simp [progAndEqBit, evalCardProg, evalCardOp, hja, hjt]⟩
  simp only [progAndEqBit, evalCardProg, evalCardOp, ↓reduceIte, hrt]
  cases ha : regs acc <;> cases hr : regs r <;> cases b <;> simp [selBool, hat, ha]
/-- Two-op gadget updating `dst := selBool (regs eqR) b (regs dst)` using scratch `tmp`. -/
def progCondConstBit {n R : ℕ} (dst eqR tmp : Fin R) (b : Bool) : List (CardOp n R) :=
  [.const tmp b, .sel dst eqR tmp dst]
/-- Exact evaluation of `progCondConstBit`. -/
theorem progCondConstBit_spec {n R : ℕ} (dst eqR tmp : Fin R) (b : Bool) (hdt : dst ≠ tmp) (het : eqR ≠ tmp)
    (x : Fin n → Bool) (regs : Fin R → Bool) :
    (progCondConstBit (n := n) dst eqR tmp b).length = 2 ∧
    (progCondConstBit (n := n) dst eqR tmp b).all CardOp.isReadOnly = true ∧
    (evalCardProg (progCondConstBit dst eqR tmp b) (x, regs)).1 = x ∧
    (evalCardProg (progCondConstBit dst eqR tmp b) (x, regs)).2 dst = selBool (regs eqR) b (regs dst) ∧
    (∀ j : Fin R, j ≠ dst → j ≠ tmp → (evalCardProg (progCondConstBit dst eqR tmp b) (x, regs)).2 j = regs j) := by
  refine ⟨rfl, rfl, rfl, ?_, fun j hjd hjt => by simp [progCondConstBit, evalCardProg, evalCardOp, hjd, hjt]⟩
  simp [progCondConstBit, evalCardProg, evalCardOp, hdt, het]
/-- Preservation, length, and read-only status of `progMuxReadInp` without requiring `p < n`. -/
private theorem progMuxReadInp_preserves {n R : ℕ} (pOff w : ℕ) (hw : pOff + w ≤ R)
    (bReg b'Reg eqReg tmp : Fin R) (hdist : bReg ≠ b'Reg ∧ bReg ≠ eqReg ∧ bReg ≠ tmp ∧
      b'Reg ≠ eqReg ∧ b'Reg ≠ tmp ∧ eqReg ≠ tmp)
    (hout : (bReg.val < pOff ∨ pOff + w ≤ bReg.val) ∧ (b'Reg.val < pOff ∨ pOff + w ≤ b'Reg.val) ∧
      (eqReg.val < pOff ∨ pOff + w ≤ eqReg.val) ∧ (tmp.val < pOff ∨ pOff + w ≤ tmp.val))
    (x : Fin n → Bool) (regs : Fin R → Bool) :
    (progMuxReadInp (n := n) pOff w hw bReg b'Reg eqReg tmp).length ≤ n * (2 * w + 3) + 1 ∧
    (progMuxReadInp (n := n) pOff w hw bReg b'Reg eqReg tmp).all CardOp.isReadOnly = true ∧
    (evalCardProg (progMuxReadInp pOff w hw bReg b'Reg eqReg tmp) (x, regs)).1 = x ∧
    (∀ r : Fin R, r ≠ bReg → r ≠ b'Reg → r ≠ eqReg → r ≠ tmp →
      (evalCardProg (progMuxReadInp pOff w hw bReg b'Reg eqReg tmp) (x, regs)).2 r = regs r) := by
  have hro : (progMuxReadInp (n := n) pOff w hw bReg b'Reg eqReg tmp).all CardOp.isReadOnly = true := by
    simp only [progMuxReadInp, List.all_cons, CardOp.isReadOnly, Bool.true_and]
    refine flatRange_all _ n _ fun _ _ => ?_
    simp only [List.all_cons, List.all_append, List.all_nil, CardOp.isReadOnly, Bool.true_and, Bool.and_true]
    exact (progEqConstBits_spec eqReg tmp pOff w hw _ hdist.2.2.2.2.2 hout.2.2.1 hout.2.2.2 x regs).2.1
  have hlen : (progMuxReadInp (n := n) pOff w hw bReg b'Reg eqReg tmp).length ≤ n * (2 * w + 3) + 1 := by
    have h1 := flatRange_length_le (2 * w + 3) n (fun i hi => CardOp.readInp i hi b'Reg ::
      (progEqConstBits eqReg tmp pOff w hw (fun k => bitOfNat i k.val) ++ [.sel bReg eqReg b'Reg bReg])) fun i _ => by
      have := (progEqConstBits_spec (n := n) eqReg tmp pOff w hw (fun k => bitOfNat i k.val)
        hdist.2.2.2.2.2 hout.2.2.1 hout.2.2.2 x regs).1
      simp only [List.length_cons, List.length_append, List.length_nil]; omega
    simp only [progMuxReadInp, List.length_cons]; omega
  let stepI (m : ℕ) (hm : m ≤ n) : List (CardOp n R) := CardOp.const (n := n) bReg false :: flatRange m fun i hi =>
    CardOp.readInp i (by omega) b'Reg ::
      (progEqConstBits eqReg tmp pOff w hw (fun k => bitOfNat i k.val) ++ [.sel bReg eqReg b'Reg bReg])
  have hgen : ∀ (m : ℕ) (hm : m ≤ n), (evalCardProg (stepI m hm) (x, regs)).1 = x ∧
      (∀ r : Fin R, r ≠ bReg → r ≠ b'Reg → r ≠ eqReg → r ≠ tmp →
        (evalCardProg (stepI m hm) (x, regs)).2 r = regs r) := by
    intro m; induction m with
    | zero => intro _; exact ⟨rfl, fun r hr _ _ _ => by simp [stepI, flatRange, evalCardProg, evalCardOp, hr]⟩
    | succ m ih =>
      intro hm; obtain ⟨ihX, ihR⟩ := ih (by omega)
      rw [show stepI (m + 1) hm = stepI m (by omega) ++ (CardOp.readInp m (by omega) b'Reg ::
        (progEqConstBits eqReg tmp pOff w hw (fun k => bitOfNat m k.val) ++ [.sel bReg eqReg b'Reg bReg])) from rfl,
        evalCardProg_append_ro _ _ _ _ ihX]
      let r1 := (evalCardProg (stepI m (by omega)) (x, regs)).2
      let r2 := (evalCardOp (.readInp m (by omega) b'Reg) (x, r1)).2
      have hst2_eq := progEqConstBits_spec (n := n) eqReg tmp pOff w hw (fun k => bitOfNat m k.val)
        hdist.2.2.2.2.2 hout.2.2.1 hout.2.2.2 x r2
      have hstep : evalCardProg (.readInp m (by omega) b'Reg ::
          (progEqConstBits eqReg tmp pOff w hw (fun k => bitOfNat m k.val) ++ [.sel bReg eqReg b'Reg bReg])) (x, r1) =
          evalCardOp (.sel bReg eqReg b'Reg bReg)
            (evalCardProg (progEqConstBits eqReg tmp pOff w hw (fun k => bitOfNat m k.val)) (x, r2)) := by
        simp only [evalCardProg, evalCardProg_append]; rfl
      rw [hstep]
      exact ⟨by simp [evalCardOp, hst2_eq.2.2.1], fun r hr1 hr2 hr3 hr4 => by
        simp only [evalCardOp, hr1, ↓reduceIte]; rw [hst2_eq.2.2.2.2 r hr3 hr4]
        simp [r2, r1, evalCardOp, hr2, ihR r hr1 hr2 hr3 hr4]⟩
  exact ⟨hlen, hro, (hgen n (Nat.le_refl n)).1, (hgen n (Nat.le_refl n)).2⟩
/-- Multiplexed read of register array `[0, S)` indexed by `w`-bit pointer at `[pOff, pOff + w)`. -/
def progMuxReadRegs {n R : ℕ} (S pOff w : ℕ) (hS : S ≤ R) (hw : pOff + w ≤ R)
    (outR eqR tmp : Fin R) : List (CardOp n R) :=
  .const outR false :: flatRange S fun j hj =>
    progEqConstBits eqR tmp pOff w hw (fun k => bitOfNat j k.val) ++ [.sel outR eqR ⟨j, by omega⟩ outR]
/-- Exact evaluation of `progMuxReadRegs`. -/
private theorem progMuxReadRegs_spec {n R : ℕ} (S pOff w : ℕ) (hS : S ≤ R) (hw : pOff + w ≤ R)
    (outR eqR tmp : Fin R) (hdist : outR ≠ eqR ∧ outR ≠ tmp ∧ eqR ≠ tmp)
    (hout : S ≤ outR.val ∧ S ≤ eqR.val ∧ S ≤ tmp.val)
    (hp : (outR.val < pOff ∨ pOff + w ≤ outR.val) ∧ (eqR.val < pOff ∨ pOff + w ≤ eqR.val) ∧
      (tmp.val < pOff ∨ pOff + w ≤ tmp.val))
    (hS2 : S ≤ 2 ^ w) (x : Fin n → Bool) (regs : Fin R → Bool) (p : Fin S)
    (hpEnc : ∀ k : Fin w, regs ⟨pOff + k.val, by omega⟩ = bitOfNat p.val k.val) :
    (progMuxReadRegs (n := n) S pOff w hS hw outR eqR tmp).length ≤ S * (2 * w + 2) + 1 ∧
    (progMuxReadRegs (n := n) S pOff w hS hw outR eqR tmp).all CardOp.isReadOnly = true ∧
    (evalCardProg (progMuxReadRegs S pOff w hS hw outR eqR tmp) (x, regs)).1 = x ∧
    (evalCardProg (progMuxReadRegs S pOff w hS hw outR eqR tmp) (x, regs)).2 outR = regs ⟨p.val, by omega⟩ ∧
    (∀ r : Fin R, r ≠ outR → r ≠ eqR → r ≠ tmp →
      (evalCardProg (progMuxReadRegs S pOff w hS hw outR eqR tmp) (x, regs)).2 r = regs r) := by
  have hro : (progMuxReadRegs (n := n) S pOff w hS hw outR eqR tmp).all CardOp.isReadOnly = true := by
    simp only [progMuxReadRegs, List.all_cons, CardOp.isReadOnly, Bool.true_and]
    refine flatRange_all _ S _ fun _ _ => ?_
    simp only [List.all_append, List.all_cons, List.all_nil, CardOp.isReadOnly, Bool.and_true]
    exact (progEqConstBits_spec eqR tmp pOff w hw _ hdist.2.2 hp.2.1 hp.2.2 x regs).2.1
  have hlen : (progMuxReadRegs (n := n) S pOff w hS hw outR eqR tmp).length ≤ S * (2 * w + 2) + 1 := by
    have h1 := flatRange_length_le (2 * w + 2) S (fun j hj =>
      progEqConstBits (n := n) eqR tmp pOff w hw (fun k => bitOfNat j k.val) ++ [.sel outR eqR ⟨j, by omega⟩ outR])
      fun j _ => by
        have := (progEqConstBits_spec (n := n) eqR tmp pOff w hw (fun k => bitOfNat j k.val)
          hdist.2.2 hp.2.1 hp.2.2 x regs).1
        simp only [List.length_append, List.length_cons, List.length_nil]; omega
    simp only [progMuxReadRegs, List.length_cons]; omega
  let stepM (m : ℕ) (hm : m ≤ S) : List (CardOp n R) := CardOp.const (n := n) outR false :: flatRange m fun j hj =>
    progEqConstBits eqR tmp pOff w hw (fun k => bitOfNat j k.val) ++ [.sel outR eqR ⟨j, by omega⟩ outR]
  have hgen : ∀ (m : ℕ) (hm : m ≤ S), (evalCardProg (stepM m hm) (x, regs)).1 = x ∧
      (evalCardProg (stepM m hm) (x, regs)).2 outR = (if p.val < m then regs ⟨p.val, by omega⟩ else false) ∧
      (∀ r : Fin R, r ≠ outR → r ≠ eqR → r ≠ tmp → (evalCardProg (stepM m hm) (x, regs)).2 r = regs r) := by
    intro m; induction m with
    | zero => intro _; exact ⟨rfl, by simp [stepM, flatRange, evalCardProg, evalCardOp],
        fun r hr _ _ => by simp [stepM, flatRange, evalCardProg, evalCardOp, hr]⟩
    | succ m ih =>
      intro hm; obtain ⟨ihX, ihO, ihR⟩ := ih (by omega)
      rw [show stepM (m + 1) hm = stepM m (by omega) ++
        (progEqConstBits eqR tmp pOff w hw (fun k => bitOfNat m k.val) ++ [.sel outR eqR ⟨m, by omega⟩ outR]) from rfl,
        evalCardProg_append_ro _ _ _ _ ihX, evalCardProg_append]
      set r1 := (evalCardProg (stepM m (by omega)) (x, regs)).2
      have heq := progEqConstBits_spec (n := n) eqR tmp pOff w hw (fun k => bitOfNat m k.val)
        hdist.2.2 hp.2.1 hp.2.2 x r1
      have hp1 : ∀ k : Fin w, r1 ⟨pOff + k.val, by omega⟩ = bitOfNat p.val k.val := fun k =>
        (ihR _ (Fin.ne_of_val_ne (by dsimp; omega)) (Fin.ne_of_val_ne (by dsimp; omega))
          (Fin.ne_of_val_ne (by dsimp; omega))).trans (hpEnc k)
      have heqIff : (∀ k : Fin w, r1 ⟨pOff + k.val, by omega⟩ = bitOfNat m k.val) ↔ p.val = m := by
        simpa [hp1] using eq_iff_bitOfNat_eq (lt_of_lt_of_le p.isLt hS2) (by omega : m < 2 ^ w)
      have hjm : (evalCardProg (progEqConstBits eqR tmp pOff w hw (fun k => bitOfNat m k.val)) (x, r1)).2
          ⟨m, by omega⟩ = regs ⟨m, by omega⟩ := by
        rw [heq.2.2.2.2 _ (Fin.ne_of_val_ne (by dsimp; omega)) (Fin.ne_of_val_ne (by dsimp; omega))]
        exact ihR _ (Fin.ne_of_val_ne (by dsimp; omega)) (Fin.ne_of_val_ne (by dsimp; omega))
          (Fin.ne_of_val_ne (by dsimp; omega))
      refine ⟨by simp [evalCardProg, evalCardOp, heq.2.2.1], ?_, fun r hr1 hr2 hr3 => by
        simp only [evalCardProg, evalCardOp, hr1, ↓reduceIte]; rw [heq.2.2.2.2 r hr2 hr3]; exact ihR r hr1 hr2 hr3⟩
      simp only [evalCardProg, evalCardOp, ↓reduceIte, heq.2.2.2.1, hjm, heq.2.2.2.2 outR hdist.1 hdist.2.1, ihO]
      by_cases hpm : p.val = m
      · simp [selBool, heqIff.mpr hpm, hpm]
      · simp [selBool, mt heqIff.mp hpm, show p.val < m + 1 ↔ p.val < m by omega]
  have hfin := hgen S (Nat.le_refl S)
  exact ⟨hlen, hro, hfin.1, by simpa [progMuxReadRegs, stepM, p.isLt] using hfin.2.1, hfin.2.2⟩
/-- Multiplexed write of register `valR` into array `[0, S)` at `w`-bit pointer `[pOff, pOff + w)`. -/
def progMuxWriteRegs {n R : ℕ} (S pOff w : ℕ) (hS : S ≤ R) (hw : pOff + w ≤ R)
    (valR eqR tmp : Fin R) : List (CardOp n R) :=
  flatRange S fun j hj =>
    progEqConstBits eqR tmp pOff w hw (fun k => bitOfNat j k.val) ++ [.sel ⟨j, by omega⟩ eqR valR ⟨j, by omega⟩]
/-- Exact evaluation of `progMuxWriteRegs`. -/
private theorem progMuxWriteRegs_spec {n R : ℕ} (S pOff w : ℕ) (hS : S ≤ R) (hw : pOff + w ≤ R)
    (valR eqR tmp : Fin R) (hdist : valR ≠ eqR ∧ valR ≠ tmp ∧ eqR ≠ tmp)
    (hout : S ≤ valR.val ∧ S ≤ eqR.val ∧ S ≤ tmp.val ∧ S ≤ pOff)
    (hp : (eqR.val < pOff ∨ pOff + w ≤ eqR.val) ∧ (tmp.val < pOff ∨ pOff + w ≤ tmp.val))
    (hS2 : S ≤ 2 ^ w) (x : Fin n → Bool) (regs : Fin R → Bool) (p : Fin S)
    (hpEnc : ∀ k : Fin w, regs ⟨pOff + k.val, by omega⟩ = bitOfNat p.val k.val) :
    (progMuxWriteRegs (n := n) S pOff w hS hw valR eqR tmp).length ≤ S * (2 * w + 2) ∧
    (progMuxWriteRegs (n := n) S pOff w hS hw valR eqR tmp).all CardOp.isReadOnly = true ∧
    (evalCardProg (progMuxWriteRegs S pOff w hS hw valR eqR tmp) (x, regs)).1 = x ∧
    (∀ j : Fin S, (evalCardProg (progMuxWriteRegs S pOff w hS hw valR eqR tmp) (x, regs)).2 ⟨j.val, by omega⟩ =
      if j = p then regs valR else regs ⟨j.val, by omega⟩) ∧
    (∀ r : Fin R, S ≤ r.val → r ≠ eqR → r ≠ tmp →
      (evalCardProg (progMuxWriteRegs S pOff w hS hw valR eqR tmp) (x, regs)).2 r = regs r) := by
  have hro : (progMuxWriteRegs (n := n) S pOff w hS hw valR eqR tmp).all CardOp.isReadOnly = true :=
    flatRange_all _ S _ fun _ _ => by
      simp only [List.all_append, List.all_cons, List.all_nil, CardOp.isReadOnly, Bool.and_true]
      exact (progEqConstBits_spec eqR tmp pOff w hw _ hdist.2.2 hp.1 hp.2 x regs).2.1
  have hlen : (progMuxWriteRegs (n := n) S pOff w hS hw valR eqR tmp).length ≤ S * (2 * w + 2) :=
    flatRange_length_le (2 * w + 2) S _ fun j _ => by
      have := (progEqConstBits_spec (n := n) eqR tmp pOff w hw (fun k => bitOfNat j k.val)
        hdist.2.2 hp.1 hp.2 x regs).1
      simp only [List.length_append, List.length_cons, List.length_nil]; omega
  let stepW (m : ℕ) (hm : m ≤ S) : List (CardOp n R) := flatRange m fun j hj =>
    progEqConstBits eqR tmp pOff w hw (fun k => bitOfNat j k.val) ++ [.sel ⟨j, by omega⟩ eqR valR ⟨j, by omega⟩]
  have hgen : ∀ (m : ℕ) (hm : m ≤ S), (evalCardProg (stepW m hm) (x, regs)).1 = x ∧
      (∀ j : Fin S, (evalCardProg (stepW m hm) (x, regs)).2 ⟨j.val, by omega⟩ =
        if j.val < m ∧ j = p then regs valR else regs ⟨j.val, by omega⟩) ∧
      (∀ r : Fin R, S ≤ r.val → r ≠ eqR → r ≠ tmp → (evalCardProg (stepW m hm) (x, regs)).2 r = regs r) := by
    intro m; induction m with
    | zero => intro _; exact ⟨rfl, fun j => by simp [stepW, flatRange, evalCardProg],
        fun r _ _ _ => by simp [stepW, flatRange, evalCardProg]⟩
    | succ m ih =>
      intro hm; obtain ⟨ihX, ihJ, ihR⟩ := ih (by omega)
      rw [show stepW (m + 1) hm = stepW m (by omega) ++
        (progEqConstBits eqR tmp pOff w hw (fun k => bitOfNat m k.val) ++ [.sel ⟨m, by omega⟩ eqR valR ⟨m, by omega⟩])
        from rfl, evalCardProg_append_ro _ _ _ _ ihX, evalCardProg_append]
      set r1 := (evalCardProg (stepW m (by omega)) (x, regs)).2
      have heq := progEqConstBits_spec (n := n) eqR tmp pOff w hw (fun k => bitOfNat m k.val)
        hdist.2.2 hp.1 hp.2 x r1
      have hp1 : ∀ k : Fin w, r1 ⟨pOff + k.val, by omega⟩ = bitOfNat p.val k.val := fun k =>
        (ihR _ (by dsimp; omega) (Fin.ne_of_val_ne (by dsimp; omega))
          (Fin.ne_of_val_ne (by dsimp; omega))).trans (hpEnc k)
      have heqIff : (∀ k : Fin w, r1 ⟨pOff + k.val, by omega⟩ = bitOfNat m k.val) ↔ p.val = m := by
        simpa [hp1] using eq_iff_bitOfNat_eq (lt_of_lt_of_le p.isLt hS2) (by omega : m < 2 ^ w)
      have hv1 : (evalCardProg (progEqConstBits eqR tmp pOff w hw (fun k => bitOfNat m k.val)) (x, r1)).2 valR =
          regs valR := by rw [heq.2.2.2.2 valR hdist.1 hdist.2.1]; exact ihR valR hout.1 hdist.1 hdist.2.1
      refine ⟨by simp [evalCardProg, evalCardOp, heq.2.2.1], fun j => ?_, fun r hr hre hrt => ?_⟩
      · have hne1 : (⟨j.val, by omega⟩ : Fin R) ≠ eqR := Fin.ne_of_val_ne (by dsimp; omega)
        have hne2 : (⟨j.val, by omega⟩ : Fin R) ≠ tmp := Fin.ne_of_val_ne (by dsimp; omega)
        simp only [evalCardProg, evalCardOp, heq.2.2.2.1, hv1]
        by_cases hjm : j.val = m
        · have hjEq : (⟨j.val, by omega⟩ : Fin R) = ⟨m, by omega⟩ := Fin.ext hjm
          simp only [hjEq, ↓reduceIte]
          rw [heq.2.2.2.2 ⟨m, by omega⟩ (Fin.ne_of_val_ne (by dsimp; omega)) (Fin.ne_of_val_ne (by dsimp; omega)),
            ← hjEq, ihJ j]
          by_cases hjp : j = p
          · subst hjp; simp [selBool, heqIff.mpr hjm, hjm]
          · have hpm : p.val ≠ m := fun e => hjp (Fin.ext (hjm.trans e.symm))
            simp [selBool, mt heqIff.mp hpm, hjp]
        · have hjNe : (⟨j.val, by omega⟩ : Fin R) ≠ ⟨m, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
          simp only [hjNe, ↓reduceIte]; rw [heq.2.2.2.2 _ hne1 hne2, ihJ j]
          simp [show j.val < m + 1 ↔ j.val < m by omega]
      · have hrm : r ≠ ⟨m, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        simp only [evalCardProg, evalCardOp, hrm, ↓reduceIte]; rw [heq.2.2.2.2 r hre hrt]; exact ihR r hr hre hrt
  have hfin := hgen S (Nat.le_refl S)
  exact ⟨hlen, hro, hfin.1, fun j => by simpa [progMuxWriteRegs, stepW, j.isLt] using hfin.2.1 j, hfin.2.2⟩
/-- Single head-movement branch matching `cur = j` and `(rD0, rD1) = d`. -/
private def moveHeadBr {n R : ℕ} (curOff w bound : ℕ) (hcur : curOff + 2 * w ≤ R)
    (rD0 rD1 eqR tmp : Fin R) (j : ℕ) (hj : j < bound) (d : HeadDir) : List (CardOp n R) :=
  progEqConstBits eqR tmp curOff w (by omega) (fun k => bitOfNat j k.val) ++
  progAndEqBit eqR tmp rD0 d.bit0 ++ progAndEqBit eqR tmp rD1 d.bit1 ++
  progCondConstBits (curOff + w) w (by omega) eqR tmp (fun k => bitOfNat (moveHead ⟨j, hj⟩ d).val k.val)
/-- Moves a `w`-bit head at `[curOff, curOff + w)` (in `Fin bound`) according to 2-bit direction `(rD0, rD1)`,
using temporary slice `[curOff + w, curOff + 2 * w)`. -/
def progMoveHead {n R : ℕ} (curOff w bound : ℕ) (hcur : curOff + 2 * w ≤ R)
    (rD0 rD1 eqR tmp : Fin R) : List (CardOp n R) :=
  (flatRange bound fun j hj =>
    moveHeadBr curOff w bound hcur rD0 rD1 eqR tmp j hj .left ++
    moveHeadBr curOff w bound hcur rD0 rD1 eqR tmp j hj .stay ++
    moveHeadBr curOff w bound hcur rD0 rD1 eqR tmp j hj .right) ++
  progCopyBits (curOff + w) curOff w (by omega) (by omega) (Or.inr (by omega))
/-- Exact evaluation of `moveHeadBr`. -/
private theorem moveHeadBr_spec {n R : ℕ} (curOff w bound : ℕ) (hcur : curOff + 2 * w ≤ R)
    (rD0 rD1 eqR tmp : Fin R) (hdist : eqR ≠ tmp ∧ rD0 ≠ eqR ∧ rD0 ≠ tmp ∧ rD1 ≠ eqR ∧ rD1 ≠ tmp)
    (hout : (eqR.val < curOff ∨ curOff + 2 * w ≤ eqR.val) ∧ (tmp.val < curOff ∨ curOff + 2 * w ≤ tmp.val) ∧
      (rD0.val < curOff ∨ curOff + 2 * w ≤ rD0.val) ∧ (rD1.val < curOff ∨ curOff + 2 * w ≤ rD1.val))
    (hb2 : bound ≤ 2 ^ w) (j : ℕ) (hj : j < bound) (d : HeadDir) (x : Fin n → Bool) (regs : Fin R → Bool)
    (p : Fin bound) (dir : HeadDir)
    (hpEnc : ∀ k : Fin w, regs ⟨curOff + k.val, by omega⟩ = bitOfNat p.val k.val)
    (hd0 : regs rD0 = dir.bit0) (hd1 : regs rD1 = dir.bit1) :
    let P := moveHeadBr (n := n) curOff w bound hcur rD0 rD1 eqR tmp j hj d
    P.length ≤ 4 * w + 5 ∧ P.all CardOp.isReadOnly = true ∧ (evalCardProg P (x, regs)).1 = x ∧
    (∀ k : Fin w, (evalCardProg P (x, regs)).2 ⟨curOff + w + k.val, by omega⟩ =
      if p.val = j ∧ dir = d then bitOfNat (moveHead p dir).val k.val else regs ⟨curOff + w + k.val, by omega⟩) ∧
    (∀ r : Fin R, (r.val < curOff + w ∨ curOff + 2 * w ≤ r.val) → r ≠ eqR → r ≠ tmp →
      (evalCardProg P (x, regs)).2 r = regs r) := by
  have h1 := progEqConstBits_spec (n := n) eqR tmp curOff w (by omega) (fun k => bitOfNat j k.val)
    hdist.1 (by omega) (by omega) x regs
  let r1 := (evalCardProg (progEqConstBits eqR tmp curOff w (by omega) (fun k => bitOfNat j k.val)) (x, regs)).2
  have h2 := progAndEqBit_spec (n := n) eqR tmp rD0 d.bit0 hdist.1 hdist.2.2.1 x r1
  let r2 := (evalCardProg (progAndEqBit eqR tmp rD0 d.bit0) (x, r1)).2
  have h3 := progAndEqBit_spec (n := n) eqR tmp rD1 d.bit1 hdist.1 hdist.2.2.2.2 x r2
  let r3 := (evalCardProg (progAndEqBit eqR tmp rD1 d.bit1) (x, r2)).2
  have h4 := progCondConstBits_spec (n := n) (curOff + w) w (by omega) eqR tmp
    (fun k => bitOfNat (moveHead ⟨j, hj⟩ d).val k.val) hdist.1 (by omega) (by omega) x r3
  have hfull : evalCardProg (moveHeadBr (n := n) curOff w bound hcur rD0 rD1 eqR tmp j hj d) (x, regs) =
      evalCardProg (progCondConstBits (curOff + w) w (by omega) eqR tmp
        (fun k => bitOfNat (moveHead ⟨j, hj⟩ d).val k.val)) (x, r3) := by
    unfold moveHeadBr
    rw [evalCardProg_append_ro, evalCardProg_append_ro, evalCardProg_append_ro]
    · exact h1.2.2.1
    · rw [evalCardProg_append_ro _ _ _ _ h1.2.2.1]; exact h2.2.2.1
    · rw [evalCardProg_append_ro, evalCardProg_append_ro _ _ _ _ h1.2.2.1]; exact h3.2.2.1
      rw [evalCardProg_append_ro _ _ _ _ h1.2.2.1]; exact h2.2.2.1
  have heqIff : (∀ k : Fin w, regs ⟨curOff + k.val, by omega⟩ = bitOfNat j k.val) ↔ p.val = j := by
    simpa [hpEnc] using eq_iff_bitOfNat_eq (lt_of_lt_of_le p.isLt hb2) (by omega : j < 2 ^ w)
  have hr3eq : r3 eqR = decide (p.val = j ∧ dir = d) := by
    have hr0 : r1 rD0 = dir.bit0 := (h1.2.2.2.2 rD0 hdist.2.1 hdist.2.2.1).trans hd0
    have hr1 : r2 rD1 = dir.bit1 := (h2.2.2.2.2 rD1 hdist.2.2.2.1 hdist.2.2.2.2).trans
      ((h1.2.2.2.2 rD1 hdist.2.2.2.1 hdist.2.2.2.2).trans hd1)
    have hE3 : r3 eqR = (r2 eqR && decide (r2 rD1 = d.bit1)) := h3.2.2.2.1
    have hE2 : r2 eqR = (r1 eqR && decide (r1 rD0 = d.bit0)) := h2.2.2.2.1
    have hE1 : r1 eqR = decide (p.val = j) := h1.2.2.2.1.trans (decide_eq_decide.mpr heqIff)
    rw [hE3, hE2, hE1]; simp only [hr0, hr1]
    cases dir <;> cases d <;> by_cases hpj : p.val = j <;> simp [HeadDir.bit0, HeadDir.bit1, hpj]
  have hr3oth : ∀ r : Fin R, r ≠ eqR → r ≠ tmp → r3 r = regs r := fun r hre hrt =>
    (h3.2.2.2.2 r hre hrt).trans ((h2.2.2.2.2 r hre hrt).trans (h1.2.2.2.2 r hre hrt))
  refine ⟨by have := h1.1; have := h2.1; have := h3.1; have := h4.1; simp only [moveHeadBr, List.length_append]; omega,
    by simp only [moveHeadBr, List.all_append, h1.2.1, h2.2.1, h3.2.1, h4.2.1, Bool.and_self],
    by rw [hfull]; exact h4.2.2.1, fun k => ?_, fun r hr hre hrt => ?_⟩
  · rw [hfull, h4.2.2.2 ⟨curOff + w + k.val, by omega⟩ (Fin.ne_of_val_ne (by dsimp; omega))]
    simp only [show curOff + w ≤ curOff + w + k.val ∧ curOff + w + k.val < curOff + w + w by omega,
      hr3eq, Nat.add_sub_cancel_left]
    rw [hr3oth _ (Fin.ne_of_val_ne (by dsimp; omega)) (Fin.ne_of_val_ne (by dsimp; omega))]
    by_cases hc : p.val = j ∧ dir = d
    · rcases hc with ⟨hpj, rfl⟩; simp [selBool, hpj, show (⟨j, hj⟩ : Fin bound) = p from Fin.ext hpj.symm]
    · simp [selBool, hc]
  · rw [hfull, h4.2.2.2 r hrt]
    simp only [show ¬(curOff + w ≤ r.val ∧ r.val < curOff + w + w) by omega, ↓reduceDIte]
    exact hr3oth r hre hrt
/-- Exact evaluation of `progMoveHead`. -/
private theorem progMoveHead_spec {n R : ℕ} (curOff w bound : ℕ) (hcur : curOff + 2 * w ≤ R)
    (rD0 rD1 eqR tmp : Fin R) (hdist : eqR ≠ tmp ∧ rD0 ≠ eqR ∧ rD0 ≠ tmp ∧ rD1 ≠ eqR ∧ rD1 ≠ tmp)
    (hout : (eqR.val < curOff ∨ curOff + 2 * w ≤ eqR.val) ∧ (tmp.val < curOff ∨ curOff + 2 * w ≤ tmp.val) ∧
      (rD0.val < curOff ∨ curOff + 2 * w ≤ rD0.val) ∧ (rD1.val < curOff ∨ curOff + 2 * w ≤ rD1.val))
    (hb2 : bound ≤ 2 ^ w) (x : Fin n → Bool) (regs : Fin R → Bool) (p : Fin bound) (dir : HeadDir)
    (hpEnc : ∀ k : Fin w, regs ⟨curOff + k.val, by omega⟩ = bitOfNat p.val k.val)
    (hd0 : regs rD0 = dir.bit0) (hd1 : regs rD1 = dir.bit1) :
    (progMoveHead (n := n) curOff w bound hcur rD0 rD1 eqR tmp).length ≤ bound * (12 * w + 15) + w ∧
    (progMoveHead (n := n) curOff w bound hcur rD0 rD1 eqR tmp).all CardOp.isReadOnly = true ∧
    (evalCardProg (progMoveHead curOff w bound hcur rD0 rD1 eqR tmp) (x, regs)).1 = x ∧
    (∀ k : Fin w, (evalCardProg (progMoveHead curOff w bound hcur rD0 rD1 eqR tmp) (x, regs)).2
      ⟨curOff + k.val, by omega⟩ = bitOfNat (moveHead p dir).val k.val) ∧
    (∀ r : Fin R, (r.val < curOff ∨ curOff + 2 * w ≤ r.val) → r ≠ eqR → r ≠ tmp →
      (evalCardProg (progMoveHead curOff w bound hcur rD0 rD1 eqR tmp) (x, regs)).2 r = regs r) := by
  let body (j : ℕ) (hj : j < bound) : List (CardOp n R) :=
    moveHeadBr curOff w bound hcur rD0 rD1 eqR tmp j hj .left ++
    moveHeadBr curOff w bound hcur rD0 rD1 eqR tmp j hj .stay ++
    moveHeadBr curOff w bound hcur rD0 rD1 eqR tmp j hj .right
  have hbody : ∀ j (hj : j < bound) (rg : Fin R → Bool),
      (∀ k : Fin w, rg ⟨curOff + k.val, by omega⟩ = bitOfNat p.val k.val) → rg rD0 = dir.bit0 → rg rD1 = dir.bit1 →
      (body j hj).length ≤ 12 * w + 15 ∧ (body j hj).all CardOp.isReadOnly = true ∧
      (evalCardProg (body j hj) (x, rg)).1 = x ∧
      (∀ k : Fin w, (evalCardProg (body j hj) (x, rg)).2 ⟨curOff + w + k.val, by omega⟩ =
        if p.val = j then bitOfNat (moveHead p dir).val k.val else rg ⟨curOff + w + k.val, by omega⟩) ∧
      (∀ r : Fin R, (r.val < curOff + w ∨ curOff + 2 * w ≤ r.val) → r ≠ eqR → r ≠ tmp →
        (evalCardProg (body j hj) (x, rg)).2 r = rg r) := fun j hj rg hpg hd0g hd1g => by
    have hL := moveHeadBr_spec curOff w bound hcur rD0 rD1 eqR tmp hdist hout hb2 j hj .left x rg p dir hpg hd0g hd1g
    let rL := (evalCardProg (moveHeadBr curOff w bound hcur rD0 rD1 eqR tmp j hj .left) (x, rg)).2
    have hLp : ∀ k : Fin w, rL ⟨curOff + k.val, by omega⟩ = bitOfNat p.val k.val := fun k =>
      (hL.2.2.2.2 _ (Or.inl (by dsimp; omega)) (Fin.ne_of_val_ne (by dsimp; omega))
        (Fin.ne_of_val_ne (by dsimp; omega))).trans (hpg k)
    have hS := moveHeadBr_spec curOff w bound hcur rD0 rD1 eqR tmp hdist hout hb2 j hj .stay x rL p dir hLp
      ((hL.2.2.2.2 rD0 (by omega) hdist.2.1 hdist.2.2.1).trans hd0g)
      ((hL.2.2.2.2 rD1 (by omega) hdist.2.2.2.1 hdist.2.2.2.2).trans hd1g)
    let rS := (evalCardProg (moveHeadBr curOff w bound hcur rD0 rD1 eqR tmp j hj .stay) (x, rL)).2
    have hSp : ∀ k : Fin w, rS ⟨curOff + k.val, by omega⟩ = bitOfNat p.val k.val := fun k =>
      (hS.2.2.2.2 _ (Or.inl (by dsimp; omega)) (Fin.ne_of_val_ne (by dsimp; omega))
        (Fin.ne_of_val_ne (by dsimp; omega))).trans (hLp k)
    have hR := moveHeadBr_spec curOff w bound hcur rD0 rD1 eqR tmp hdist hout hb2 j hj .right x rS p dir hSp
      ((hS.2.2.2.2 rD0 (by omega) hdist.2.1 hdist.2.2.1).trans
        ((hL.2.2.2.2 rD0 (by omega) hdist.2.1 hdist.2.2.1).trans hd0g))
      ((hS.2.2.2.2 rD1 (by omega) hdist.2.2.2.1 hdist.2.2.2.2).trans
        ((hL.2.2.2.2 rD1 (by omega) hdist.2.2.2.1 hdist.2.2.2.2).trans hd1g))
    have hev : evalCardProg (body j hj) (x, rg) =
        evalCardProg (moveHeadBr curOff w bound hcur rD0 rD1 eqR tmp j hj .right) (x, rS) := by
      unfold body; rw [evalCardProg_append_ro, evalCardProg_append_ro _ _ _ _ hL.2.2.1]
      rw [evalCardProg_append_ro _ _ _ _ hL.2.2.1]; exact hS.2.2.1
    refine ⟨by have := hL.1; have := hS.1; have := hR.1; simp only [body, List.length_append]; omega,
      by simp only [body, List.all_append, hL.2.1, hS.2.1, hR.2.1, Bool.and_self],
      by rw [hev]; exact hR.2.2.1, fun k => ?_, fun r hr hre hrt => ?_⟩
    · rw [hev, hR.2.2.2.1 k]; dsimp only [rS]; rw [hS.2.2.2.1 k]; dsimp only [rL]; rw [hL.2.2.2.1 k]
      cases dir <;> by_cases hpj : p.val = j <;> simp [hpj]
    · rw [hev]; exact (hR.2.2.2.2 r hr hre hrt).trans ((hS.2.2.2.2 r hr hre hrt).trans (hL.2.2.2.2 r hr hre hrt))
  have hro : (progMoveHead (n := n) curOff w bound hcur rD0 rD1 eqR tmp).all CardOp.isReadOnly = true := by
    simp only [progMoveHead, List.all_append, Bool.and_eq_true]
    exact ⟨flatRange_all _ bound _ fun j hj => (hbody j hj regs hpEnc hd0 hd1).2.1,
      (progCopyBits_spec (curOff + w) curOff w (by omega) (by omega) (Or.inr (by omega)) x regs).2.1⟩
  have hlen : (progMoveHead (n := n) curOff w bound hcur rD0 rD1 eqR tmp).length ≤ bound * (12 * w + 15) + w := by
    have h1 := flatRange_length_le (12 * w + 15) bound _ fun j hj => (hbody j hj regs hpEnc hd0 hd1).1
    dsimp only [body] at h1
    have h2 := (progCopyBits_spec (n := n) (curOff + w) curOff w (by omega) (by omega) (Or.inr (by omega)) x regs).1
    simp only [progMoveHead, List.length_append]; omega
  let pref (m : ℕ) (hm : m ≤ bound) : List (CardOp n R) := flatRange m fun j hj => body j (by omega)
  have hloop : ∀ (m : ℕ) (hm : m ≤ bound), (evalCardProg (pref m hm) (x, regs)).1 = x ∧
      (p.val < m → ∀ k : Fin w, (evalCardProg (pref m hm) (x, regs)).2 ⟨curOff + w + k.val, by omega⟩ =
        bitOfNat (moveHead p dir).val k.val) ∧
      (∀ r : Fin R, (r.val < curOff + w ∨ curOff + 2 * w ≤ r.val) → r ≠ eqR → r ≠ tmp →
        (evalCardProg (pref m hm) (x, regs)).2 r = regs r) := by
    intro m; induction m with
    | zero => intro _; exact ⟨rfl, fun h => absurd h (Nat.not_lt_zero _), fun _ _ _ _ => rfl⟩
    | succ m ih =>
      intro hm; obtain ⟨ihX, ihN, ihR⟩ := ih (by omega)
      rw [show pref (m + 1) hm = pref m (by omega) ++ body m hm from rfl, evalCardProg_append_ro _ _ _ _ ihX]
      let rM := (evalCardProg (pref m (by omega)) (x, regs)).2
      have hB := hbody m hm rM
        (fun k => (ihR _ (Or.inl (by dsimp; omega)) (Fin.ne_of_val_ne (by dsimp; omega))
          (Fin.ne_of_val_ne (by dsimp; omega))).trans (hpEnc k))
        ((ihR rD0 (by omega) hdist.2.1 hdist.2.2.1).trans hd0)
        ((ihR rD1 (by omega) hdist.2.2.2.1 hdist.2.2.2.2).trans hd1)
      refine ⟨hB.2.2.1, fun hlt k => ?_, fun r hr hre hrt => (hB.2.2.2.2 r hr hre hrt).trans (ihR r hr hre hrt)⟩
      rw [hB.2.2.2.1 k]; by_cases hpm : p.val = m; · simp [hpm]
      · simp only [hpm, ↓reduceIte]; exact ihN (by omega) k
  have hfin := hloop bound (Nat.le_refl bound)
  have hcp := progCopyBits_spec (n := n) (R := R) (curOff + w) curOff w (by omega) (by omega) (Or.inr (by omega)) x
  refine ⟨hlen, hro, evalCardProg_ro_fst _ hro _, fun k => ?_, fun r hr hre hrt => ?_⟩
  · change (evalCardProg (pref bound (Nat.le_refl bound) ++
      progCopyBits (curOff + w) curOff w (by omega) (by omega) (Or.inr (by omega))) (x, regs)).2 _ = _
    rw [evalCardProg_append_ro _ _ _ _ hfin.1, (hcp _).2.2]
    simpa [show curOff ≤ curOff + k.val ∧ curOff + k.val < curOff + w by omega] using hfin.2.1 p.isLt k
  · change (evalCardProg (pref bound (Nat.le_refl bound) ++
      progCopyBits (curOff + w) curOff w (by omega) (by omega) (Or.inr (by omega))) (x, regs)).2 r = _
    rw [evalCardProg_append_ro _ _ _ _ hfin.1, (hcp _).2.2]
    simp only [show ¬(curOff ≤ r.val ∧ r.val < curOff + w) by omega, ↓reduceDIte]
    exact hfin.2.2 r (by omega) hre hrt
/-- Minimum register count needed by `tmSimProg` for `SpaceTM` `M` on length-`n` input and `S` work cells. -/
def tmMinRegs (M : SpaceTM) (n S : ℕ) : ℕ :=
  S + 2 * Nat.clog 2 (S + 1) + 2 * Nat.clog 2 (n + 2) + 2 * Nat.clog 2 (M.states + 1) + 11
/-- Register-file encoding invariant for `TMConfig n S M`. -/
def TMEncoded (M : SpaceTM) {n S R : ℕ} (hR : tmMinRegs M n S ≤ R)
    (regs : Fin R → Bool) (cfg : TMConfig n S M) : Prop :=
  (∀ j : Fin S, regs ⟨j.val, by unfold tmMinRegs at hR; omega⟩ = cfg.tape j) ∧
  (∀ k : Fin (Nat.clog 2 (S + 1)),
    regs ⟨S + k.val, by unfold tmMinRegs at hR; omega⟩ = bitOfNat cfg.workHead.val k.val) ∧
  (∀ k : Fin (Nat.clog 2 (n + 2)),
    regs ⟨S + 2 * Nat.clog 2 (S + 1) + k.val, by unfold tmMinRegs at hR; omega⟩ = bitOfNat cfg.inHead.val k.val) ∧
  (∀ k : Fin (Nat.clog 2 (M.states + 1)),
    regs ⟨S + 2 * Nat.clog 2 (S + 1) + 2 * Nat.clog 2 (n + 2) + k.val, by unfold tmMinRegs at hR; omega⟩ =
      bitOfNat cfg.state.val k.val)
/-- Packs a transition output `(q', w', dIn, dWork)` into a contiguous `(wQ + 5)`-bit vector. -/
private def tmTransVec {s : ℕ} (wQ : ℕ) (res : Fin s × Bool × HeadDir × HeadDir) (k : Fin (wQ + 5)) : Bool :=
  if k.val < wQ then bitOfNat res.1.val k.val
  else if k.val = wQ then res.2.1
  else if k.val = wQ + 1 then res.2.2.1.bit0
  else if k.val = wQ + 2 then res.2.2.1.bit1
  else if k.val = wQ + 3 then res.2.2.2.bit0
  else res.2.2.2.bit1
/-- Compiles one transition-table entry `(q, optIn, bWork)` into a single `(wQ + 5)`-bit conditional write. -/
private def tmTransBranch (M : SpaceTM) {n S R : ℕ} (hR : tmMinRegs M n S ≤ R)
    (q : Fin M.states) (optIn : Option Bool) (bWork : Bool) : List (CardOp n R) :=
  let wW := Nat.clog 2 (S + 1); let wI := Nat.clog 2 (n + 2); let wQ := Nat.clog 2 (M.states + 1)
  let offQ := S + 2 * wW + 2 * wI; let base := offQ + 2 * wQ + 5
  let rInVal : Fin R := ⟨base, by unfold tmMinRegs at hR; omega⟩
  let rInEnd : Fin R := ⟨base + 1, by unfold tmMinRegs at hR; omega⟩
  let rTapeV : Fin R := ⟨base + 2, by unfold tmMinRegs at hR; omega⟩
  let rEq : Fin R := ⟨base + 3, by unfold tmMinRegs at hR; omega⟩
  let rTmp : Fin R := ⟨base + 4, by unfold tmMinRegs at hR; omega⟩
  progEqConstBits rEq rTmp offQ wQ (by unfold tmMinRegs at hR; omega) (fun k => bitOfNat q.val k.val) ++
  (match optIn with
    | none => progAndEqBit rEq rTmp rInEnd true
    | some b => progAndEqBit rEq rTmp rInEnd false ++ progAndEqBit rEq rTmp rInVal b) ++
  progAndEqBit rEq rTmp rTapeV bWork ++
  progCondConstBits (offQ + wQ) (wQ + 5) (by unfold tmMinRegs at hR; omega) rEq rTmp
    (tmTransVec wQ (M.trans q optIn bWork))
/-- Exact evaluation of `tmTransBranch`. -/
private theorem tmTransBranch_spec (M : SpaceTM) {n S R : ℕ} (hR : tmMinRegs M n S ≤ R)
    (q : Fin M.states) (optIn : Option Bool) (bWork : Bool) (x : Fin n → Bool) (regs : Fin R → Bool)
    (cfg : TMConfig n S M) (henc : TMEncoded M hR regs cfg)
    (hin : (if regs ⟨S + 2 * Nat.clog 2 (S + 1) + 2 * Nat.clog 2 (n + 2) + 2 * Nat.clog 2 (M.states + 1) + 6,
        by unfold tmMinRegs at hR; omega⟩ then none
      else some (regs ⟨S + 2 * Nat.clog 2 (S + 1) + 2 * Nat.clog 2 (n + 2) + 2 * Nat.clog 2 (M.states + 1) + 5,
        by unfold tmMinRegs at hR; omega⟩)) = tmReadInput x cfg.inHead)
    (htp : regs ⟨S + 2 * Nat.clog 2 (S + 1) + 2 * Nat.clog 2 (n + 2) + 2 * Nat.clog 2 (M.states + 1) + 7,
      by unfold tmMinRegs at hR; omega⟩ = cfg.tape cfg.workHead) :
    let wW := Nat.clog 2 (S + 1); let wI := Nat.clog 2 (n + 2); let wQ := Nat.clog 2 (M.states + 1)
    let offQ := S + 2 * wW + 2 * wI; let base := offQ + 2 * wQ + 5
    let P := tmTransBranch (n := n) M hR q optIn bWork
    let hit := cfg.state = q ∧ tmReadInput x cfg.inHead = optIn ∧ cfg.tape cfg.workHead = bWork
    P.length ≤ 4 * wQ + 17 ∧ P.all CardOp.isReadOnly = true ∧ (evalCardProg P (x, regs)).1 = x ∧
    (∀ k : Fin (wQ + 5), (evalCardProg P (x, regs)).2 ⟨offQ + wQ + k.val, by unfold tmMinRegs at hR; omega⟩ =
      if hit then tmTransVec wQ (M.trans q optIn bWork) k
      else regs ⟨offQ + wQ + k.val, by unfold tmMinRegs at hR; omega⟩) ∧
    (∀ r : Fin R, (r.val < offQ + wQ ∨ r.val = base ∨ r.val = base + 1 ∨ r.val = base + 2) →
      (evalCardProg P (x, regs)).2 r = regs r) := by
  let wW := Nat.clog 2 (S + 1); let wI := Nat.clog 2 (n + 2); let wQ := Nat.clog 2 (M.states + 1)
  let offQ := S + 2 * wW + 2 * wI; let base := offQ + 2 * wQ + 5
  let rInVal : Fin R := ⟨base, by unfold tmMinRegs at hR; omega⟩
  let rInEnd : Fin R := ⟨base + 1, by unfold tmMinRegs at hR; omega⟩
  let rTapeV : Fin R := ⟨base + 2, by unfold tmMinRegs at hR; omega⟩
  let rEq : Fin R := ⟨base + 3, by unfold tmMinRegs at hR; omega⟩
  let rTmp : Fin R := ⟨base + 4, by unfold tmMinRegs at hR; omega⟩
  let pMatch : List (CardOp n R) :=
    progEqConstBits rEq rTmp offQ wQ (by unfold tmMinRegs at hR; omega) (fun k => bitOfNat q.val k.val) ++
    (match optIn with
      | none => progAndEqBit rEq rTmp rInEnd true
      | some b => progAndEqBit rEq rTmp rInEnd false ++ progAndEqBit rEq rTmp rInVal b) ++
    progAndEqBit rEq rTmp rTapeV bWork
  have hq2 : M.states < 2 ^ wQ := lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_pow_clog (by decide) _)
  have h1 := progEqConstBits_spec (n := n) rEq rTmp offQ wQ (by unfold tmMinRegs at hR; omega)
    (fun k => bitOfNat q.val k.val) (Fin.ne_of_val_ne (by dsimp [rEq, rTmp]; omega))
    (Or.inr (by dsimp [rEq, base]; omega)) (Or.inr (by dsimp [rTmp, base]; omega)) x regs
  have hMatch : pMatch.length ≤ 2 * wQ + 7 ∧ pMatch.all CardOp.isReadOnly = true ∧
      (evalCardProg pMatch (x, regs)).1 = x ∧
      (evalCardProg pMatch (x, regs)).2 rEq =
        decide (cfg.state = q ∧ tmReadInput x cfg.inHead = optIn ∧ cfg.tape cfg.workHead = bWork) ∧
      (∀ r : Fin R, r ≠ rEq → r ≠ rTmp → (evalCardProg pMatch (x, regs)).2 r = regs r) := by
    let r1 := (evalCardProg (progEqConstBits rEq rTmp offQ wQ (by unfold tmMinRegs at hR; omega)
      (fun k => bitOfNat q.val k.val)) (x, regs)).2
    have hqIff : (∀ k : Fin wQ, regs ⟨offQ + k.val, by unfold tmMinRegs at hR; omega⟩ = bitOfNat q.val k.val) ↔
        cfg.state = q := by
      have heqN := eq_iff_bitOfNat_eq (lt_trans cfg.state.isLt hq2) (lt_trans q.isLt hq2)
      have hst : ∀ k : Fin wQ, regs ⟨offQ + k.val, by unfold tmMinRegs at hR; omega⟩ = bitOfNat cfg.state.val k.val :=
        fun k => henc.2.2.2 k
      simpa [hst, Fin.ext_iff] using heqN
    have hr1eq : r1 rEq = decide (cfg.state = q) := h1.2.2.2.1.trans (decide_eq_decide.mpr hqIff)
    let fv := @Fin.ne_of_val_ne R
    have hne1 : rEq ≠ rTmp := fv (by dsimp [rEq, rTmp]; omega)
    have hE : rInEnd ≠ rEq ∧ rInEnd ≠ rTmp := ⟨fv (by dsimp [rInEnd, rEq]; omega), fv (by dsimp [rInEnd, rTmp]; omega)⟩
    have hV : rInVal ≠ rEq ∧ rInVal ≠ rTmp := ⟨fv (by dsimp [rInVal, rEq]; omega), fv (by dsimp [rInVal, rTmp]; omega)⟩
    have hT : rTapeV ≠ rEq ∧ rTapeV ≠ rTmp := ⟨fv (by dsimp [rTapeV, rEq]; omega), fv (by dsimp [rTapeV, rTmp]; omega)⟩
    have htp' : regs rTapeV = cfg.tape cfg.workHead := htp
    have hin' : (if regs rInEnd then none else some (regs rInVal)) = tmReadInput x cfg.inHead := hin
    cases optIn with
    | none =>
      have h2 := progAndEqBit_spec (n := n) rEq rTmp rInEnd true hne1 hE.2 x r1
      let r2 := (evalCardProg (progAndEqBit rEq rTmp rInEnd true) (x, r1)).2
      have h3 := progAndEqBit_spec (n := n) rEq rTmp rTapeV bWork hne1 hT.2 x r2
      have hev : evalCardProg pMatch (x, regs) = evalCardProg (progAndEqBit rEq rTmp rTapeV bWork) (x, r2) := by
        unfold pMatch; rw [evalCardProg_append_ro, evalCardProg_append_ro _ _ _ _ h1.2.2.1]
        rw [evalCardProg_append_ro _ _ _ _ h1.2.2.1]; exact h2.2.2.1
      refine ⟨by have := h1.1; simp only [pMatch, List.length_append, h2.1, h3.1]; omega,
        by simp only [pMatch, List.all_append, h1.2.1, h2.2.1, h3.2.1, Bool.and_self],
        by rw [hev]; exact h3.2.2.1, ?_, fun r hre hrt => by
          rw [hev]; exact (h3.2.2.2.2 r hre hrt).trans ((h2.2.2.2.2 r hre hrt).trans (h1.2.2.2.2 r hre hrt))⟩
      have hE3 : (evalCardProg pMatch (x, regs)).2 rEq = (r2 rEq && decide (r2 rTapeV = bWork)) := by
        rw [hev]; exact h3.2.2.2.1
      have hEnd1 : r1 rInEnd = regs rInEnd := h1.2.2.2.2 rInEnd hE.1 hE.2
      have hTp2 : r2 rTapeV = cfg.tape cfg.workHead :=
        (h2.2.2.2.2 rTapeV hT.1 hT.2).trans ((h1.2.2.2.2 rTapeV hT.1 hT.2).trans htp')
      rw [hE3, show r2 rEq = (r1 rEq && decide (r1 rInEnd = true)) from h2.2.2.2.1, hr1eq]
      simp only [hEnd1, hTp2, ← hin']
      cases regs rInEnd <;> by_cases hqs : cfg.state = q <;> cases bWork <;> cases cfg.tape cfg.workHead <;> simp [hqs]
    | some b =>
      have h2a := progAndEqBit_spec (n := n) rEq rTmp rInEnd false hne1 hE.2 x r1
      let r2a := (evalCardProg (progAndEqBit rEq rTmp rInEnd false) (x, r1)).2
      have h2b := progAndEqBit_spec (n := n) rEq rTmp rInVal b hne1 hV.2 x r2a
      let r2b := (evalCardProg (progAndEqBit rEq rTmp rInVal b) (x, r2a)).2
      have h3 := progAndEqBit_spec (n := n) rEq rTmp rTapeV bWork hne1 hT.2 x r2b
      have hev : evalCardProg pMatch (x, regs) = evalCardProg (progAndEqBit rEq rTmp rTapeV bWork) (x, r2b) := by
        unfold pMatch
        rw [evalCardProg_append_ro, evalCardProg_append_ro _ _ _ _ h1.2.2.1, evalCardProg_append_ro _ _ _ _ h2a.2.2.1]
        rw [evalCardProg_append_ro _ _ _ _ h1.2.2.1, evalCardProg_append_ro _ _ _ _ h2a.2.2.1]; exact h2b.2.2.1
      refine ⟨by have := h1.1; simp only [pMatch, List.length_append, h2a.1, h2b.1, h3.1]; omega,
        by simp only [pMatch, List.all_append, h1.2.1, h2a.2.1, h2b.2.1, h3.2.1, Bool.and_self],
        by rw [hev]; exact h3.2.2.1, ?_, fun r hre hrt => by
          rw [hev]; exact (h3.2.2.2.2 r hre hrt).trans ((h2b.2.2.2.2 r hre hrt).trans
            ((h2a.2.2.2.2 r hre hrt).trans (h1.2.2.2.2 r hre hrt)))⟩
      have hE3 : (evalCardProg pMatch (x, regs)).2 rEq = (r2b rEq && decide (r2b rTapeV = bWork)) := by
        rw [hev]; exact h3.2.2.2.1
      have hEnd1 : r1 rInEnd = regs rInEnd := h1.2.2.2.2 rInEnd hE.1 hE.2
      have hVal2 : r2a rInVal = regs rInVal :=
        (h2a.2.2.2.2 rInVal hV.1 hV.2).trans (h1.2.2.2.2 rInVal hV.1 hV.2)
      have hTp2 : r2b rTapeV = cfg.tape cfg.workHead := (h2b.2.2.2.2 rTapeV hT.1 hT.2).trans
        ((h2a.2.2.2.2 rTapeV hT.1 hT.2).trans ((h1.2.2.2.2 rTapeV hT.1 hT.2).trans htp'))
      rw [hE3, show r2b rEq = (r2a rEq && decide (r2a rInVal = b)) from h2b.2.2.2.1,
        show r2a rEq = (r1 rEq && decide (r1 rInEnd = false)) from h2a.2.2.2.1, hr1eq]
      simp only [hEnd1, hVal2, hTp2, ← hin']
      cases regs rInEnd <;> cases regs rInVal <;> cases b <;> by_cases hqs : cfg.state = q <;>
        cases bWork <;> cases cfg.tape cfg.workHead <;> simp [hqs]
  let pCond := progCondConstBits (n := n) (offQ + wQ) (wQ + 5) (by unfold tmMinRegs at hR; omega) rEq rTmp
    (tmTransVec wQ (M.trans q optIn bWork))
  let rM := (evalCardProg pMatch (x, regs)).2
  have hC := progCondConstBits_spec (n := n) (offQ + wQ) (wQ + 5) (by unfold tmMinRegs at hR; omega) rEq rTmp
    (tmTransVec wQ (M.trans q optIn bWork)) (Fin.ne_of_val_ne (by dsimp [rEq, rTmp]; omega))
    (Or.inr (by dsimp [rEq, base]; omega)) (Or.inr (by dsimp [rTmp, base]; omega)) x rM
  have hfull : evalCardProg (tmTransBranch (n := n) M hR q optIn bWork) (x, regs) = evalCardProg pCond (x, rM) := by
    change evalCardProg (pMatch ++ pCond) (x, regs) = _; exact evalCardProg_append_ro _ _ _ _ hMatch.2.2.1
  refine ⟨by change (pMatch ++ pCond).length ≤ _; dsimp only [pCond]
             have := hMatch.1; have := hC.1; simp only [List.length_append]; omega,
    by change (pMatch ++ pCond).all CardOp.isReadOnly = true; dsimp only [pCond]
       simp only [List.all_append, hMatch.2.1, hC.2.1, Bool.and_self],
    by rw [hfull]; exact hC.2.2.1, fun k => ?_, fun r hr => ?_⟩
  · rw [hfull]; dsimp only [pCond]
    rw [hC.2.2.2 ⟨offQ + wQ + k.val, by unfold tmMinRegs at hR; omega⟩
      (Fin.ne_of_val_ne (by dsimp [rTmp, base]; omega))]
    simp only [show offQ + wQ ≤ offQ + wQ + k.val ∧ offQ + wQ + k.val < offQ + wQ + (wQ + 5) by omega,
      Nat.add_sub_cancel_left]
    dsimp only [rM]
    rw [hMatch.2.2.2.1, hMatch.2.2.2.2 _ (Fin.ne_of_val_ne (by dsimp [rEq, base]; omega))
      (Fin.ne_of_val_ne (by dsimp [rTmp, base]; omega))]
    by_cases hc : cfg.state = q ∧ tmReadInput x cfg.inHead = optIn ∧ cfg.tape cfg.workHead = bWork <;>
      simp [selBool, hc] <;> rfl
  · rw [hfull]; dsimp only [pCond]; rw [hC.2.2.2 r (Fin.ne_of_val_ne (by dsimp [rTmp, base] at hr ⊢; omega))]
    simp only [show ¬(offQ + wQ ≤ r.val ∧ r.val < offQ + wQ + (wQ + 5)) by
      dsimp only [base, offQ, wW, wI, wQ] at hr ⊢; omega, ↓reduceDIte]
    exact hMatch.2.2.2.2 r (Fin.ne_of_val_ne (by dsimp [rEq, base] at hr ⊢; omega))
      (Fin.ne_of_val_ne (by dsimp [rTmp, base] at hr ⊢; omega))
/-- All 6 symbol-pair transition branches for state `q` of `SpaceTM` `M`. -/
private def tmTransState (M : SpaceTM) {n S R : ℕ} (hR : tmMinRegs M n S ≤ R) (q : Fin M.states) :
    List (CardOp n R) :=
  tmTransBranch M hR q none false ++ tmTransBranch M hR q none true ++
  tmTransBranch M hR q (some false) false ++ tmTransBranch M hR q (some false) true ++
  tmTransBranch M hR q (some true) false ++ tmTransBranch M hR q (some true) true
/-- Compiles one full step of `SpaceTM` `M` into a read-only `CardProg` using `[DK21-E4]` `SEL(eq, b', b)`. -/
def tmStepProg (M : SpaceTM) {n S R : ℕ} (hR : tmMinRegs M n S ≤ R) : List (CardOp n R) :=
  let wW := Nat.clog 2 (S + 1); let wI := Nat.clog 2 (n + 2); let wQ := Nat.clog 2 (M.states + 1)
  let offI := S + 2 * wW; let offQ := offI + 2 * wI; let base := offQ + 2 * wQ + 5
  have hR' : base + 6 ≤ R := by unfold tmMinRegs at hR; omega
  let rNewSym : Fin R := ⟨offQ + 2 * wQ, by omega⟩; let rDIn0 : Fin R := ⟨offQ + 2 * wQ + 1, by omega⟩
  let rDIn1 : Fin R := ⟨offQ + 2 * wQ + 2, by omega⟩; let rDWk0 : Fin R := ⟨offQ + 2 * wQ + 3, by omega⟩
  let rDWk1 : Fin R := ⟨offQ + 2 * wQ + 4, by omega⟩; let rInVal : Fin R := ⟨base, by omega⟩
  let rInEnd : Fin R := ⟨base + 1, by omega⟩; let rTapeV : Fin R := ⟨base + 2, by omega⟩
  let rEq : Fin R := ⟨base + 3, by omega⟩; let rTmp : Fin R := ⟨base + 4, by omega⟩
  let rTmp2 : Fin R := ⟨base + 5, by omega⟩
  progMuxReadInp offI wI (by omega) rInVal rTmp2 rEq rTmp ++
  progEqConstBits rInEnd rTmp offI wI (by omega) (fun k => bitOfNat n k.val) ++
  progMuxReadRegs S S wW (by omega) (by omega) rTapeV rEq rTmp ++
  flatRange M.states (fun q hq => tmTransState M hR ⟨q, hq⟩) ++
  progMuxWriteRegs S S wW (by omega) (by omega) rNewSym rEq rTmp ++
  progMoveHead S wW S (by omega) rDWk0 rDWk1 rEq rTmp ++
  progMoveHead offI wI (n + 1) (by omega) rDIn0 rDIn1 rEq rTmp ++
  progCopyBits (offQ + wQ) offQ wQ (by omega) (by omega) (Or.inr (by omega))
/-- Upper bound on `CardOp` length of one compiled `SpaceTM` step. -/
def tmStepLenBound (M : SpaceTM) (n S : ℕ) : ℕ :=
  let wW := Nat.clog 2 (S + 1); let wI := Nat.clog 2 (n + 2); let wQ := Nat.clog 2 (M.states + 1)
  (n * (2 * wI + 3) + 1) + (2 * wI + 1) + (S * (2 * wW + 2) + 1) +
  M.states * (24 * wQ + 102) + S * (2 * wW + 2) + (S * (12 * wW + 15) + wW) +
  ((n + 1) * (12 * wI + 15) + wI) + wQ
/-- Exact simulation specification for one step `tmStepProg`. -/
private theorem tmStepProg_spec (M : SpaceTM) {n S R : ℕ} (hR : tmMinRegs M n S ≤ R)
    (x : Fin n → Bool) (regs : Fin R → Bool) (cfg : TMConfig n S M) (henc : TMEncoded M hR regs cfg) :
    (tmStepProg (n := n) M hR).length ≤ tmStepLenBound M n S ∧
    (tmStepProg (n := n) M hR).all CardOp.isReadOnly = true ∧
    (evalCardProg (tmStepProg M hR) (x, regs)).1 = x ∧
    TMEncoded M hR (evalCardProg (tmStepProg M hR) (x, regs)).2 (tmStep M x cfg) := by
  let wW := Nat.clog 2 (S + 1); let wI := Nat.clog 2 (n + 2); let wQ := Nat.clog 2 (M.states + 1)
  let offI := S + 2 * wW; let offQ := offI + 2 * wI; let base := offQ + 2 * wQ + 5
  have hR' : base + 6 ≤ R := by unfold tmMinRegs at hR; omega
  let rNewSym : Fin R := ⟨offQ + 2 * wQ, by omega⟩; let rDIn0 : Fin R := ⟨offQ + 2 * wQ + 1, by omega⟩
  let rDIn1 : Fin R := ⟨offQ + 2 * wQ + 2, by omega⟩; let rDWk0 : Fin R := ⟨offQ + 2 * wQ + 3, by omega⟩
  let rDWk1 : Fin R := ⟨offQ + 2 * wQ + 4, by omega⟩; let rInVal : Fin R := ⟨base, by omega⟩
  let rInEnd : Fin R := ⟨base + 1, by omega⟩; let rTapeV : Fin R := ⟨base + 2, by omega⟩
  let rEq : Fin R := ⟨base + 3, by omega⟩; let rTmp : Fin R := ⟨base + 4, by omega⟩
  let rTmp2 : Fin R := ⟨base + 5, by omega⟩
  have hS2 : S ≤ 2 ^ wW := le_trans (Nat.le_succ S) (Nat.le_pow_clog (by decide) _)
  have hn2 : n + 1 ≤ 2 ^ wI := le_trans (Nat.le_succ (n + 1)) (Nat.le_pow_clog (by decide) _)
  let fv := @Fin.ne_of_val_ne R
  have hdMux : rInVal ≠ rTmp2 ∧ rInVal ≠ rEq ∧ rInVal ≠ rTmp ∧ rTmp2 ≠ rEq ∧ rTmp2 ≠ rTmp ∧ rEq ≠ rTmp :=
    ⟨fv (by dsimp [rInVal, rTmp2]; omega), fv (by dsimp [rInVal, rEq]; omega), fv (by dsimp [rInVal, rTmp]; omega),
     fv (by dsimp [rTmp2, rEq]; omega), fv (by dsimp [rTmp2, rTmp]; omega), fv (by dsimp [rEq, rTmp]; omega)⟩
  have hoMux := (⟨Or.inr (by dsimp [rInVal, base, offQ]; omega), Or.inr (by dsimp [rTmp2, base, offQ]; omega),
    Or.inr (by dsimp [rEq, base, offQ]; omega), Or.inr (by dsimp [rTmp, base, offQ]; omega)⟩ :
    (rInVal.val < offI ∨ offI + wI ≤ rInVal.val) ∧ (rTmp2.val < offI ∨ offI + wI ≤ rTmp2.val) ∧
    (rEq.val < offI ∨ offI + wI ≤ rEq.val) ∧ (rTmp.val < offI ∨ offI + wI ≤ rTmp.val))
  have h1aP := progMuxReadInp_preserves (n := n) offI wI (by unfold tmMinRegs at hR; omega)
    rInVal rTmp2 rEq rTmp hdMux hoMux x regs
  let r1a := (evalCardProg (progMuxReadInp offI wI (by unfold tmMinRegs at hR; omega) rInVal rTmp2 rEq rTmp)
    (x, regs)).2
  have h1a_lt : ∀ r : Fin R, r.val < base → r1a r = regs r := fun r hr =>
    h1aP.2.2.2 r (fv (by dsimp [rInVal]; omega)) (fv (by dsimp [rTmp2]; omega))
      (fv (by dsimp [rEq]; omega)) (fv (by dsimp [rTmp]; omega))
  have h1b := progEqConstBits_spec (n := n) rInEnd rTmp offI wI (by unfold tmMinRegs at hR; omega)
    (fun k => bitOfNat n k.val) (fv (by dsimp [rInEnd, rTmp]; omega))
    (Or.inr (by dsimp [rInEnd, base, offQ]; omega)) hoMux.2.2.2 x r1a
  let r1b := (evalCardProg (progEqConstBits rInEnd rTmp offI wI (by unfold tmMinRegs at hR; omega)
    (fun k => bitOfNat n k.val)) (x, r1a)).2
  have h1b_lt : ∀ r : Fin R, r.val < base → r1b r = regs r := fun r hr =>
    (h1b.2.2.2.2 r (fv (by dsimp [rInEnd]; omega)) (fv (by dsimp [rTmp]; omega))).trans (h1a_lt r hr)
  have h1b_in : (if r1b rInEnd then none else some (r1b rInVal)) = tmReadInput x cfg.inHead := by
    have heqIff : (∀ k : Fin wI, r1a ⟨offI + k.val, by unfold tmMinRegs at hR; omega⟩ = bitOfNat n k.val) ↔
        cfg.inHead.val = n := by
      have hp1 : ∀ k : Fin wI, r1a ⟨offI + k.val, by unfold tmMinRegs at hR; omega⟩ = bitOfNat cfg.inHead.val k.val :=
        fun k => (h1a_lt _ (by dsimp [offI, offQ, base]; omega)).trans (henc.2.2.1 k)
      simpa [hp1] using eq_iff_bitOfNat_eq (lt_of_lt_of_le cfg.inHead.isLt hn2) (by omega : n < 2 ^ wI)
    have hend : r1b rInEnd = decide (cfg.inHead.val = n) := h1b.2.2.2.1.trans (decide_eq_decide.mpr heqIff)
    rw [hend]; unfold tmReadInput
    by_cases hlt : cfg.inHead.val < n
    · have hne : cfg.inHead.val ≠ n := by omega
      simp only [hlt, hne, decide_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
      have hmux := progMuxReadInp_spec (n := n) offI wI (by unfold tmMinRegs at hR; omega) rInVal rTmp2 rEq rTmp
        hdMux hoMux x regs ⟨cfg.inHead.val, hlt⟩ (by omega) (by omega) henc.2.2.1
      dsimp only [r1b]; rw [h1b.2.2.2.2 rInVal (fv (by dsimp [rInVal, rInEnd]; omega)) hdMux.2.2.1]
      exact congrArg some hmux.2.2.2.1
    · have heqN : cfg.inHead.val = n := by have := cfg.inHead.isLt; omega
      simp [heqN]
  have h2 := progMuxReadRegs_spec (n := n) S S wW (by unfold tmMinRegs at hR; omega)
    (by unfold tmMinRegs at hR; omega) rTapeV rEq rTmp
    ⟨fv (by dsimp [rTapeV, rEq]; omega), fv (by dsimp [rTapeV, rTmp]; omega), hdMux.2.2.2.2.2⟩
    ⟨by dsimp [rTapeV, base, offQ, offI]; omega, by dsimp [rEq, base, offQ, offI]; omega,
     by dsimp [rTmp, base, offQ, offI]; omega⟩
    ⟨Or.inr (by dsimp [rTapeV, base, offQ, offI]; omega), Or.inr (by dsimp [rEq, base, offQ, offI]; omega),
     Or.inr (by dsimp [rTmp, base, offQ, offI]; omega)⟩ hS2 x r1b cfg.workHead
    (fun k => (h1b_lt _ (by dsimp [base, offQ, offI]; omega)).trans (henc.2.1 k))
  let r2 := (evalCardProg (progMuxReadRegs S S wW (by unfold tmMinRegs at hR; omega) (by unfold tmMinRegs at hR; omega)
    rTapeV rEq rTmp) (x, r1b)).2
  have h2_lt : ∀ r : Fin R, r.val < base → r2 r = regs r := fun r hr =>
    (h2.2.2.2.2 r (fv (by dsimp [rTapeV]; omega)) (fv (by dsimp [rEq]; omega)) (fv (by dsimp [rTmp]; omega))).trans
      (h1b_lt r hr)
  have h2_enc : TMEncoded M hR r2 cfg :=
    ⟨fun j => (h2_lt _ (by dsimp [base, offQ, offI]; omega)).trans (henc.1 j),
     fun k => (h2_lt _ (by dsimp [base, offQ, offI]; omega)).trans (henc.2.1 k),
     fun k => (h2_lt _ (by dsimp [base, offQ, offI]; omega)).trans (henc.2.2.1 k),
     fun k => (h2_lt _ (by dsimp [base, offQ, offI]; omega)).trans (henc.2.2.2 k)⟩
  have h2_in : (if r2 rInEnd then none else some (r2 rInVal)) = tmReadInput x cfg.inHead := by
    dsimp only [r2]
    simp only [h2.2.2.2.2 rInEnd (fv (by dsimp [rInEnd, rTapeV]; omega)) (fv (by dsimp [rInEnd, rEq]; omega))
      (fv (by dsimp [rInEnd, rTmp]; omega)), h2.2.2.2.2 rInVal (fv (by dsimp [rInVal, rTapeV]; omega))
      hdMux.2.1 hdMux.2.2.1, h1b_in]
  have h2_tp : r2 rTapeV = cfg.tape cfg.workHead :=
    h2.2.2.2.1.trans ((h1b_lt _ (by dsimp [base, offQ, offI]; omega)).trans (henc.1 cfg.workHead))
  -- Phase 3: transition table scan over all `M.states` × 6 symbol pairs.
  let resT := M.trans cfg.state (tmReadInput x cfg.inHead) (cfg.tape cfg.workHead)
  have hState : ∀ (q : Fin M.states) (rg : Fin R → Bool), TMEncoded M hR rg cfg →
      (if rg rInEnd then none else some (rg rInVal)) = tmReadInput x cfg.inHead →
      rg rTapeV = cfg.tape cfg.workHead →
      (tmTransState (n := n) M hR q).length ≤ 24 * wQ + 102 ∧
      (tmTransState (n := n) M hR q).all CardOp.isReadOnly = true ∧
      (evalCardProg (tmTransState M hR q) (x, rg)).1 = x ∧
      (∀ k : Fin (wQ + 5), (evalCardProg (tmTransState M hR q) (x, rg)).2
        ⟨offQ + wQ + k.val, by unfold tmMinRegs at hR; omega⟩ =
        if cfg.state = q then tmTransVec wQ resT k
        else rg ⟨offQ + wQ + k.val, by unfold tmMinRegs at hR; omega⟩) ∧
      (∀ r : Fin R, (r.val < offQ + wQ ∨ r.val = base ∨ r.val = base + 1 ∨ r.val = base + 2) →
        (evalCardProg (tmTransState M hR q) (x, rg)).2 r = rg r) := fun q rg hE hI hT => by
    have inv : ∀ opt bw rg0, TMEncoded M hR rg0 cfg →
        (if rg0 rInEnd then none else some (rg0 rInVal)) = tmReadInput x cfg.inHead →
        rg0 rTapeV = cfg.tape cfg.workHead →
        TMEncoded M hR (evalCardProg (tmTransBranch M hR q opt bw) (x, rg0)).2 cfg ∧
        (if (evalCardProg (tmTransBranch M hR q opt bw) (x, rg0)).2 rInEnd then none
          else some ((evalCardProg (tmTransBranch M hR q opt bw) (x, rg0)).2 rInVal)) = tmReadInput x cfg.inHead ∧
        (evalCardProg (tmTransBranch M hR q opt bw) (x, rg0)).2 rTapeV = cfg.tape cfg.workHead :=
      fun opt bw rg0 hE0 hI0 hT0 => by
        have hp := (tmTransBranch_spec M hR q opt bw x rg0 cfg hE0 hI0 hT0).2.2.2.2
        refine ⟨⟨fun j => (hp _ (Or.inl (by dsimp [offQ, offI]; omega))).trans (hE0.1 j),
          fun k => (hp _ (Or.inl (by dsimp [offQ, offI]; omega))).trans (hE0.2.1 k),
          fun k => (hp _ (Or.inl (by dsimp [offQ, offI]; omega))).trans (hE0.2.2.1 k),
          fun k => (hp _ (Or.inl (by dsimp [offQ, offI]; omega))).trans (hE0.2.2.2 k)⟩, ?_, ?_⟩
        · rw [hp rInEnd (Or.inr (Or.inr (Or.inl rfl))), hp rInVal (Or.inr (Or.inl rfl))]; exact hI0
        · rw [hp rTapeV (Or.inr (Or.inr (Or.inr rfl)))]; exact hT0
    have b0 := tmTransBranch_spec M hR q none false x rg cfg hE hI hT
    let t0 := (evalCardProg (tmTransBranch M hR q none false) (x, rg)).2; have i0 := inv none false rg hE hI hT
    have b1 := tmTransBranch_spec M hR q none true x t0 cfg i0.1 i0.2.1 i0.2.2
    let t1 := (evalCardProg (tmTransBranch M hR q none true) (x, t0)).2; have i1 := inv none true t0 i0.1 i0.2.1 i0.2.2
    have b2 := tmTransBranch_spec M hR q (some false) false x t1 cfg i1.1 i1.2.1 i1.2.2
    let t2 := (evalCardProg (tmTransBranch M hR q (some false) false) (x, t1)).2
    have i2 := inv (some false) false t1 i1.1 i1.2.1 i1.2.2
    have b3 := tmTransBranch_spec M hR q (some false) true x t2 cfg i2.1 i2.2.1 i2.2.2
    let t3 := (evalCardProg (tmTransBranch M hR q (some false) true) (x, t2)).2
    have i3 := inv (some false) true t2 i2.1 i2.2.1 i2.2.2
    have b4 := tmTransBranch_spec M hR q (some true) false x t3 cfg i3.1 i3.2.1 i3.2.2
    let t4 := (evalCardProg (tmTransBranch M hR q (some true) false) (x, t3)).2
    have i4 := inv (some true) false t3 i3.1 i3.2.1 i3.2.2
    have b5 := tmTransBranch_spec M hR q (some true) true x t4 cfg i4.1 i4.2.1 i4.2.2
    have hEqS : evalCardProg (tmTransState M hR q) (x, rg) =
        evalCardProg (tmTransBranch M hR q (some true) true) (x, t4) := by
      let bP o w := tmTransBranch (n := n) M hR q o w
      change evalCardProg (((((bP none false ++ bP none true) ++ bP (some false) false) ++
        bP (some false) true) ++ bP (some true) false) ++ bP (some true) true) (x, rg) = _
      have e1 : evalCardProg (bP none false ++ bP none true) (x, rg) = (x, t1) :=
        by rw [evalCardProg_append_ro _ _ _ _ b0.2.2.1]; exact Prod.ext b1.2.2.1 rfl
      have e2 : evalCardProg ((bP none false ++ bP none true) ++ bP (some false) false) (x, rg) = (x, t2) :=
        by rw [evalCardProg_append, e1]; exact Prod.ext b2.2.2.1 rfl
      have e3 : evalCardProg (((bP none false ++ bP none true) ++ bP (some false) false) ++
          bP (some false) true) (x, rg) = (x, t3) := by rw [evalCardProg_append, e2]; exact Prod.ext b3.2.2.1 rfl
      have e4 : evalCardProg ((((bP none false ++ bP none true) ++ bP (some false) false) ++
          bP (some false) true) ++ bP (some true) false) (x, rg) = (x, t4) :=
        by rw [evalCardProg_append, e3]; exact Prod.ext b4.2.2.1 rfl
      rw [evalCardProg_append, e4]
    refine ⟨by have := b0.1; have := b1.1; have := b2.1; have := b3.1; have := b4.1; have := b5.1
               simp only [tmTransState, List.length_append]; omega,
      by simp only [tmTransState, List.all_append, b0.2.1, b1.2.1, b2.2.1, b3.2.1, b4.2.1, b5.2.1, Bool.and_self],
      by rw [hEqS]; exact b5.2.2.1, fun k => ?_, fun r hr => ?_⟩
    · rw [hEqS]; dsimp only [offQ, offI, wW, wI, wQ]
      rw [b5.2.2.2.1 k]; dsimp only [t4]; rw [b4.2.2.2.1 k]; dsimp only [t3]
      rw [b3.2.2.2.1 k]; dsimp only [t2]; rw [b2.2.2.2.1 k]; dsimp only [t1]
      rw [b1.2.2.2.1 k]; dsimp only [t0]; rw [b0.2.2.2.1 k]
      by_cases hqs : cfg.state = q
      · subst hqs; cases hri : tmReadInput x cfg.inHead with
        | none => cases htp' : cfg.tape cfg.workHead <;> simp [resT, hri, htp']
        | some bv => cases bv <;> cases htp' : cfg.tape cfg.workHead <;> simp [resT, hri, htp']
      · simp [hqs]
    · rw [hEqS]
      exact (b5.2.2.2.2 r hr).trans ((b4.2.2.2.2 r hr).trans ((b3.2.2.2.2 r hr).trans
        ((b2.2.2.2.2 r hr).trans ((b1.2.2.2.2 r hr).trans (b0.2.2.2.2 r hr)))))
  let trLoop (m : ℕ) (hm : m ≤ M.states) : List (CardOp n R) := flatRange m fun q hq => tmTransState M hR ⟨q, by omega⟩
  have hTr : ∀ (m : ℕ) (hm : m ≤ M.states), (evalCardProg (trLoop m hm) (x, r2)).1 = x ∧
      (cfg.state.val < m → ∀ k : Fin (wQ + 5),
        (evalCardProg (trLoop m hm) (x, r2)).2 ⟨offQ + wQ + k.val, by unfold tmMinRegs at hR; omega⟩ =
          tmTransVec wQ resT k) ∧
      (∀ r : Fin R, (r.val < offQ + wQ ∨ r.val = base ∨ r.val = base + 1 ∨ r.val = base + 2) →
        (evalCardProg (trLoop m hm) (x, r2)).2 r = r2 r) := by
    intro m; induction m with
    | zero => intro _; exact ⟨rfl, fun h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩
    | succ m ih =>
      intro hm; obtain ⟨ihX, ihM, ihP⟩ := ih (by omega)
      rw [show trLoop (m + 1) hm = trLoop m (by omega) ++ tmTransState M hR ⟨m, hm⟩ from rfl,
        evalCardProg_append_ro _ _ _ _ ihX]
      let rT := (evalCardProg (trLoop m (by omega)) (x, r2)).2
      have hSt := hState ⟨m, hm⟩ rT
        ⟨fun j => (ihP _ (Or.inl (by dsimp [offQ, offI]; omega))).trans (h2_enc.1 j),
         fun k => (ihP _ (Or.inl (by dsimp [offQ, offI]; omega))).trans (h2_enc.2.1 k),
         fun k => (ihP _ (Or.inl (by dsimp [offQ, offI]; omega))).trans (h2_enc.2.2.1 k),
         fun k => (ihP _ (Or.inl (by dsimp [offQ, offI]; omega))).trans (h2_enc.2.2.2 k)⟩
        (by dsimp only [rT]; simp only [ihP rInEnd (Or.inr (Or.inr (Or.inl rfl))),
              ihP rInVal (Or.inr (Or.inl rfl)), h2_in])
        (by dsimp only [rT]; rw [ihP rTapeV (Or.inr (Or.inr (Or.inr rfl)))]; exact h2_tp)
      refine ⟨hSt.2.2.1, fun hlt k => ?_, fun r hr => (hSt.2.2.2.2 r hr).trans (ihP r hr)⟩
      rw [hSt.2.2.2.1 k]
      by_cases hsm : cfg.state = ⟨m, hm⟩
      · simp [hsm]
      · have : cfg.state.val < m := by have : cfg.state.val ≠ m := fun e => hsm (Fin.ext e); omega
        simp only [hsm, ↓reduceIte]; exact ihM this k
  have hTrF := hTr M.states (Nat.le_refl M.states)
  let r3 := (evalCardProg (trLoop M.states (Nat.le_refl M.states)) (x, r2)).2
  have h3V := hTrF.2.1 cfg.state.isLt
  have h3Q : ∀ k : Fin wQ, r3 ⟨offQ + wQ + k.val, by unfold tmMinRegs at hR; omega⟩ = bitOfNat resT.1.val k.val :=
    fun k => by simpa [tmTransVec, k.isLt] using h3V ⟨k.val, by omega⟩
  have h3Sym : r3 rNewSym = resT.2.1 := by
    simpa [rNewSym, tmTransVec, show offQ + wQ + wQ = offQ + 2 * wQ by omega] using h3V ⟨wQ, by omega⟩
  have h3I0 : r3 rDIn0 = resT.2.2.1.bit0 := by
    simpa [rDIn0, tmTransVec, show offQ + wQ + (wQ + 1) = offQ + 2 * wQ + 1 by omega] using h3V ⟨wQ + 1, by omega⟩
  have h3I1 : r3 rDIn1 = resT.2.2.1.bit1 := by
    simpa [rDIn1, tmTransVec, show offQ + wQ + (wQ + 2) = offQ + 2 * wQ + 2 by omega] using h3V ⟨wQ + 2, by omega⟩
  have h3W0 : r3 rDWk0 = resT.2.2.2.bit0 := by
    simpa [rDWk0, tmTransVec, show offQ + wQ + (wQ + 3) = offQ + 2 * wQ + 3 by omega] using h3V ⟨wQ + 3, by omega⟩
  have h3W1 : r3 rDWk1 = resT.2.2.2.bit1 := by
    simpa [rDWk1, tmTransVec, show offQ + wQ + (wQ + 4) = offQ + 2 * wQ + 4 by omega] using h3V ⟨wQ + 4, by omega⟩
  have h3_lt : ∀ r : Fin R, r.val < offQ + wQ → r3 r = regs r := fun r hr =>
    (hTrF.2.2 r (Or.inl hr)).trans (h2_lt r (by dsimp [base]; omega))
  have h4 := progMuxWriteRegs_spec (n := n) S S wW (by omega) (by omega) rNewSym rEq rTmp
    ⟨fv (by dsimp [rNewSym, rEq, base]; omega), fv (by dsimp [rNewSym, rTmp, base]; omega), hdMux.2.2.2.2.2⟩
    ⟨by dsimp [rNewSym, offQ, offI]; omega, by dsimp [rEq, base, offQ, offI]; omega,
     by dsimp [rTmp, base, offQ, offI]; omega, le_refl S⟩
    ⟨Or.inr (by dsimp [rEq, base, offQ, offI]; omega), Or.inr (by dsimp [rTmp, base, offQ, offI]; omega)⟩
    hS2 x r3 cfg.workHead (fun k => (h3_lt _ (by dsimp [offQ, offI]; omega)).trans (henc.2.1 k))
  let r4 := (evalCardProg (progMuxWriteRegs S S wW (by omega) (by omega) rNewSym rEq rTmp) (x, r3)).2
  have h4p : ∀ r : Fin R, S ≤ r.val → r.val < base → r4 r = r3 r := fun r hs hb =>
    h4.2.2.2.2 r hs (fv (by dsimp [rEq]; omega)) (fv (by dsimp [rTmp]; omega))
  have h5 := progMoveHead_spec (n := n) S wW S (by omega) rDWk0 rDWk1 rEq rTmp
    ⟨hdMux.2.2.2.2.2, fv (by dsimp [rDWk0, rEq, base]; omega), fv (by dsimp [rDWk0, rTmp, base]; omega),
     fv (by dsimp [rDWk1, rEq, base]; omega), fv (by dsimp [rDWk1, rTmp, base]; omega)⟩
    ⟨Or.inr (by dsimp [rEq, base, offQ, offI]; omega), Or.inr (by dsimp [rTmp, base, offQ, offI]; omega),
     Or.inr (by dsimp [rDWk0, offQ, offI]; omega), Or.inr (by dsimp [rDWk1, offQ, offI]; omega)⟩
    hS2 x r4 cfg.workHead resT.2.2.2
    (fun k => (h4p _ (by dsimp; omega) (by dsimp [base, offQ, offI]; omega)).trans
      ((h3_lt _ (by dsimp [offQ, offI]; omega)).trans (henc.2.1 k)))
    ((h4p rDWk0 (by dsimp [rDWk0, offQ, offI]; omega) (by dsimp [rDWk0, base]; omega)).trans h3W0)
    ((h4p rDWk1 (by dsimp [rDWk1, offQ, offI]; omega) (by dsimp [rDWk1, base]; omega)).trans h3W1)
  let r5 := (evalCardProg (progMoveHead S wW S (by omega) rDWk0 rDWk1 rEq rTmp) (x, r4)).2
  have h5p : ∀ r : Fin R, (r.val < S ∨ offI ≤ r.val) → r.val < base → r5 r = r4 r := fun r ho hb =>
    h5.2.2.2.2 r (by dsimp [offI] at ho; omega) (fv (by dsimp [rEq]; omega)) (fv (by dsimp [rTmp]; omega))
  have h6 := progMoveHead_spec (n := n) offI wI (n + 1) (by omega) rDIn0 rDIn1 rEq rTmp
    ⟨hdMux.2.2.2.2.2, fv (by dsimp [rDIn0, rEq, base]; omega), fv (by dsimp [rDIn0, rTmp, base]; omega),
     fv (by dsimp [rDIn1, rEq, base]; omega), fv (by dsimp [rDIn1, rTmp, base]; omega)⟩
    ⟨Or.inr (by dsimp [rEq, base, offQ]; omega), Or.inr (by dsimp [rTmp, base, offQ]; omega),
     Or.inr (by dsimp [rDIn0, offQ]; omega), Or.inr (by dsimp [rDIn1, offQ]; omega)⟩
    hn2 x r5 cfg.inHead resT.2.2.1
    (fun k => (h5p _ (Or.inr (by dsimp; omega)) (by dsimp [base, offQ]; omega)).trans
      ((h4p _ (by dsimp [offI]; omega) (by dsimp [base, offQ]; omega)).trans
        ((h3_lt _ (by dsimp [offQ]; omega)).trans (henc.2.2.1 k))))
    ((h5p rDIn0 (Or.inr (by dsimp [rDIn0, offQ]; omega)) (by dsimp [rDIn0, base]; omega)).trans
      ((h4p rDIn0 (by dsimp [rDIn0, offQ, offI]; omega) (by dsimp [rDIn0, base]; omega)).trans h3I0))
    ((h5p rDIn1 (Or.inr (by dsimp [rDIn1, offQ]; omega)) (by dsimp [rDIn1, base]; omega)).trans
      ((h4p rDIn1 (by dsimp [rDIn1, offQ, offI]; omega) (by dsimp [rDIn1, base]; omega)).trans h3I1))
  let p1a := progMuxReadInp (n := n) offI wI (by omega) rInVal rTmp2 rEq rTmp
  let p1b := progEqConstBits (n := n) rInEnd rTmp offI wI (by omega) (fun k => bitOfNat n k.val)
  let p2 := progMuxReadRegs (n := n) S S wW (by omega) (by omega) rTapeV rEq rTmp
  let p3 := trLoop M.states (Nat.le_refl M.states)
  let p4 := progMuxWriteRegs (n := n) S S wW (by omega) (by omega) rNewSym rEq rTmp
  let p5 := progMoveHead (n := n) S wW S (by omega) rDWk0 rDWk1 rEq rTmp
  let p6 := progMoveHead (n := n) offI wI (n + 1) (by omega) rDIn0 rDIn1 rEq rTmp
  let p7 := progCopyBits (n := n) (R := R) (offQ + wQ) offQ wQ (by omega) (by omega) (Or.inr (by omega))
  let r6 := (evalCardProg p6 (x, r5)).2
  have h6p : ∀ r : Fin R, (r.val < offI ∨ offQ ≤ r.val) → r.val < base → r6 r = r5 r := fun r ho hb =>
    h6.2.2.2.2 r (by dsimp [offQ] at ho; omega) (fv (by dsimp [rEq]; omega)) (fv (by dsimp [rTmp]; omega))
  have h7 := progCopyBits_spec (n := n) (offQ + wQ) offQ wQ (by omega) (by omega) (Or.inr (by omega)) x r6
  have hro : (tmStepProg (n := n) M hR).all CardOp.isReadOnly = true := by
    change (((((((p1a ++ p1b) ++ p2) ++ p3) ++ p4) ++ p5) ++ p6) ++ p7).all CardOp.isReadOnly = true
    dsimp only [p1a, p1b, p2, p3, p4, p5, p6, p7, trLoop]
    simp only [List.all_append, h1aP.2.1, h1b.2.1, h2.2.1, h4.2.1, h5.2.1, h6.2.1, h7.2.1, Bool.and_true, Bool.true_and]
    exact flatRange_all _ M.states _ fun q hq => (hState ⟨q, hq⟩ r2 h2_enc h2_in h2_tp).2.1
  have hlen : (tmStepProg (n := n) M hR).length ≤ tmStepLenBound M n S := by
    change (((((((p1a ++ p1b) ++ p2) ++ p3) ++ p4) ++ p5) ++ p6) ++ p7).length ≤ tmStepLenBound M n S
    have htrLen := flatRange_length_le (24 * wQ + 102) M.states (fun q hq => tmTransState (n := n) M hR ⟨q, by omega⟩)
      fun q hq => (hState ⟨q, by omega⟩ r2 h2_enc h2_in h2_tp).1
    have hL1a := h1aP.1; have hL1b := h1b.1; have hL2 := h2.1; have hL4 := h4.1
    have hL5 := h5.1; have hL6 := h6.1; have hL7 := h7.1
    dsimp only [p1a, p1b, p2, p3, p4, p5, p6, p7, trLoop]
    dsimp only [wW, wI, wQ] at htrLen hL1a hL1b hL2 hL4 hL5 hL6 hL7 ⊢
    simp only [tmStepLenBound, List.length_append]; omega
  have hfull : evalCardProg (tmStepProg M hR) (x, regs) = evalCardProg p7 (x, r6) := by
    change evalCardProg (((((((p1a ++ p1b) ++ p2) ++ p3) ++ p4) ++ p5) ++ p6) ++ p7) (x, regs) = _
    have e1 : evalCardProg (p1a ++ p1b) (x, regs) = (x, r1b) := by
      rw [evalCardProg_append_ro _ _ _ _ h1aP.2.2.1]; exact Prod.ext h1b.2.2.1 rfl
    have e2 : evalCardProg ((p1a ++ p1b) ++ p2) (x, regs) = (x, r2) := by
      rw [evalCardProg_append, e1]; exact Prod.ext h2.2.2.1 rfl
    have e3 : evalCardProg (((p1a ++ p1b) ++ p2) ++ p3) (x, regs) = (x, r3) := by
      rw [evalCardProg_append, e2]; exact Prod.ext hTrF.1 rfl
    have e4 : evalCardProg ((((p1a ++ p1b) ++ p2) ++ p3) ++ p4) (x, regs) = (x, r4) := by
      rw [evalCardProg_append, e3]; exact Prod.ext h4.2.2.1 rfl
    have e5 : evalCardProg (((((p1a ++ p1b) ++ p2) ++ p3) ++ p4) ++ p5) (x, regs) = (x, r5) := by
      rw [evalCardProg_append, e4]; exact Prod.ext h5.2.2.1 rfl
    rw [evalCardProg_append, evalCardProg_append, e5]; exact congrArg (evalCardProg p7) (Prod.ext h6.2.2.1 rfl)
  refine ⟨hlen, hro, by rw [hfull]; dsimp only [p7]; rw [h7.2.2], ⟨fun j => ?_, fun k => ?_, fun k => ?_, fun k => ?_⟩⟩
  · rw [hfull]; dsimp only [p7]; rw [h7.2.2]
    simp only [show ¬(offQ ≤ j.val ∧ j.val < offQ + wQ) by dsimp [offQ, offI]; omega, ↓reduceDIte]
    rw [h6p _ (Or.inl (by dsimp [offI]; omega)) (by dsimp [base, offQ, offI]; omega),
      h5p _ (Or.inl j.isLt) (by dsimp [base, offQ, offI]; omega)]
    dsimp only [r4]; rw [h4.2.2.2.1 j, h3Sym, h3_lt _ (by dsimp [offQ, offI]; omega), henc.1 j]; rfl
  · rw [hfull]; dsimp only [p7]; rw [h7.2.2]
    simp only [show ¬(offQ ≤ S + k.val ∧ S + k.val < offQ + wQ) by dsimp [offQ, offI]; omega, ↓reduceDIte]
    rw [h6p _ (Or.inl (by dsimp [offI]; omega)) (by dsimp [base, offQ, offI]; omega)]; exact h5.2.2.2.1 k
  · rw [hfull]; dsimp only [p7]; rw [h7.2.2]
    simp only [show ¬(offQ ≤ S + 2 * Nat.clog 2 (S + 1) + k.val ∧ S + 2 * Nat.clog 2 (S + 1) + k.val < offQ + wQ) by
      dsimp [offQ, offI, wW]; omega, ↓reduceDIte]
    exact h6.2.2.2.1 k
  · rw [hfull]; dsimp only [p7]; rw [h7.2.2]
    have hqIn : offQ ≤ S + 2 * Nat.clog 2 (S + 1) + 2 * Nat.clog 2 (n + 2) + k.val ∧
        S + 2 * Nat.clog 2 (S + 1) + 2 * Nat.clog 2 (n + 2) + k.val < offQ + wQ := by
      dsimp [offQ, offI, wW, wI, wQ]; omega
    simp only [hqIn, and_self, ↓reduceDIte, show S + 2 * Nat.clog 2 (S + 1) + 2 * Nat.clog 2 (n + 2) + k.val - offQ =
      k.val by dsimp [offQ, offI, wW, wI]; omega]
    rw [h6p _ (Or.inr (by dsimp; omega)) (by dsimp [base]; omega),
      h5p _ (Or.inr (by dsimp [offQ]; omega)) (by dsimp [base]; omega),
      h4p _ (by dsimp [offQ, offI]; omega) (by dsimp [base]; omega)]; exact h3Q k
/-- Full read-only `CardProg` simulating `t` steps of `SpaceTM` `M` on length-`n` input and `S` work cells;
writes final acceptance bit into register `tmMinRegs M n S - 1`. -/
def tmSimProg (M : SpaceTM) {n S R : ℕ} (hR : tmMinRegs M n S ≤ R) (t : ℕ) : List (CardOp n R) :=
  let wW := Nat.clog 2 (S + 1); let wI := Nat.clog 2 (n + 2); let wQ := Nat.clog 2 (M.states + 1)
  let offI := S + 2 * wW; let offQ := offI + 2 * wI; let base := offQ + 2 * wQ + 5
  have hR' : base + 6 ≤ R := by unfold tmMinRegs at hR; omega
  let rEq : Fin R := ⟨base + 3, by omega⟩; let rTmp : Fin R := ⟨base + 4, by omega⟩
  let rOut : Fin R := ⟨base + 5, by omega⟩
  progConstBits 0 (offQ + wQ) (by omega)
    (fun k => if offQ ≤ k.val then bitOfNat M.initState.val (k.val - offQ) else false) ++
  flatRange t (fun _ _ => tmStepProg M hR) ++
  progEvalPredBits M.states offQ wQ (by omega) rOut rEq rTmp M.accept
/-- Upper bound on `CardOp` length of `tmSimProg`. -/
def tmSimLenBound (M : SpaceTM) (n S t : ℕ) : ℕ :=
  let wW := Nat.clog 2 (S + 1); let wI := Nat.clog 2 (n + 2); let wQ := Nat.clog 2 (M.states + 1)
  S + 2 * wW + 2 * wI + wQ + t * tmStepLenBound M n S + (1 + M.states * (2 * wQ + 3))
/-- Exact correctness, read-only status, and length bound of `tmSimProg`. -/
theorem tmSimProg_spec (M : SpaceTM) {n S R : ℕ} (hS : 1 ≤ S) (hR : tmMinRegs M n S ≤ R) (t : ℕ)
    (x : Fin n → Bool) (r0 : Fin R → Bool) :
    (tmSimProg (n := n) M hR t).length ≤ tmSimLenBound M n S t ∧
    (tmSimProg (n := n) M hR t).all CardOp.isReadOnly = true ∧
    (evalCardProg (tmSimProg M hR t) (x, r0)).1 = x ∧
    (evalCardProg (tmSimProg M hR t) (x, r0)).2 ⟨tmMinRegs M n S - 1, by unfold tmMinRegs at hR ⊢; omega⟩ =
      tmDecides hS M t x := by
  let wW := Nat.clog 2 (S + 1); let wI := Nat.clog 2 (n + 2); let wQ := Nat.clog 2 (M.states + 1)
  let offI := S + 2 * wW; let offQ := offI + 2 * wI; let base := offQ + 2 * wQ + 5
  have hR' : base + 6 ≤ R := by unfold tmMinRegs at hR; omega
  let rEq : Fin R := ⟨base + 3, by omega⟩; let rTmp : Fin R := ⟨base + 4, by omega⟩
  let rOut : Fin R := ⟨base + 5, by omega⟩
  let initV : Fin (offQ + wQ) → Bool := fun k => if offQ ≤ k.val then bitOfNat M.initState.val (k.val - offQ) else false
  let pInit : List (CardOp n R) := progConstBits 0 (offQ + wQ) (by omega) initV
  have hi := progConstBits_spec (n := n) (R := R) 0 (offQ + wQ) (by omega) initV x r0
  have hInitEnc : TMEncoded M hR (evalCardProg pInit (x, r0)).2 (tmInitConfig n S hS M) := by
    change TMEncoded M hR (evalCardProg (progConstBits 0 (offQ + wQ) _ initV) (x, r0)).2 _
    rw [hi.2.2]
    refine ⟨fun j => by simp [initV, tmInitConfig, show j.val < offQ + wQ by dsimp [offQ, offI]; omega,
        show ¬(offQ ≤ j.val) by dsimp [offQ, offI]; omega],
      fun k => by simp [initV, tmInitConfig, bitOfNat, show S + k.val < offQ + wQ by dsimp [offQ, offI, wW]; omega,
        show ¬(offQ ≤ S + k.val) by dsimp [offQ, offI, wW]; omega],
      fun k => by simp [initV, tmInitConfig, bitOfNat,
        show S + 2 * Nat.clog 2 (S + 1) + k.val < offQ + wQ by dsimp [offQ, offI, wW, wI]; omega,
        show ¬(offQ ≤ S + 2 * Nat.clog 2 (S + 1) + k.val) by dsimp [offQ, offI, wW, wI]; omega],
      fun k => by simp [initV, tmInitConfig,
        show S + 2 * Nat.clog 2 (S + 1) + 2 * Nat.clog 2 (n + 2) + k.val < offQ + wQ by
          dsimp [offQ, offI, wW, wI, wQ]; omega,
        show offQ ≤ S + 2 * Nat.clog 2 (S + 1) + 2 * Nat.clog 2 (n + 2) + k.val by dsimp [offQ, offI, wW, wI]; omega,
        show S + 2 * Nat.clog 2 (S + 1) + 2 * Nat.clog 2 (n + 2) + k.val - offQ = k.val by
          dsimp [offQ, offI, wW, wI]; omega]⟩
  let rInit := (evalCardProg pInit (x, r0)).2
  have hInitX : (evalCardProg pInit (x, r0)).1 = x := by
    change (evalCardProg (progConstBits 0 (offQ + wQ) _ initV) (x, r0)).1 = x; rw [hi.2.2]
  have hLoop : ∀ k : ℕ, (evalCardProg (flatRange k fun _ _ => tmStepProg M hR) (x, rInit)).1 = x ∧
      TMEncoded M hR (evalCardProg (flatRange k fun _ _ => tmStepProg M hR) (x, rInit)).2
        (tmExec M x (tmInitConfig n S hS M) k) := by
    intro k; induction k with
    | zero => exact ⟨rfl, hInitEnc⟩
    | succ k ih =>
      rw [flatRange, evalCardProg_append_ro _ _ _ _ ih.1]
      have hs := tmStepProg_spec M hR x _ (tmExec M x (tmInitConfig n S hS M) k) ih.2
      exact ⟨hs.2.2.1, hs.2.2.2⟩
  let rExec := (evalCardProg (flatRange t fun _ _ => tmStepProg M hR) (x, rInit)).2
  have hExecF := hLoop t
  have hq2 : M.states ≤ 2 ^ wQ := le_trans (Nat.le_succ _) (Nat.le_pow_clog (by decide) _)
  have hAcc := progEvalPredBits_spec (n := n) M.states offQ wQ (by unfold tmMinRegs at hR; omega) rOut rEq rTmp M.accept
    ⟨Fin.ne_of_val_ne (by dsimp [rOut, rEq]; omega), Fin.ne_of_val_ne (by dsimp [rOut, rTmp]; omega),
     Fin.ne_of_val_ne (by dsimp [rEq, rTmp]; omega)⟩
    ⟨Or.inr (by dsimp [rOut, base]; omega), Or.inr (by dsimp [rEq, base]; omega), Or.inr (by dsimp [rTmp, base]; omega)⟩
    hq2 x rExec (tmExec M x (tmInitConfig n S hS M) t).state hExecF.2.2.2.2
  have hStepSpec := tmStepProg_spec M hR x rInit (tmInitConfig n S hS M) hInitEnc
  have hro : (tmSimProg (n := n) M hR t).all CardOp.isReadOnly = true := by
    change ((pInit ++ flatRange t fun _ _ => tmStepProg M hR) ++
      progEvalPredBits M.states offQ wQ (by unfold tmMinRegs at hR; omega) rOut rEq rTmp M.accept).all
      CardOp.isReadOnly = true
    simp only [pInit, List.all_append, hi.2.1, hAcc.2.1, Bool.true_and, Bool.and_true]
    exact flatRange_all _ t _ fun _ _ => hStepSpec.2.1
  have hlen : (tmSimProg (n := n) M hR t).length ≤ tmSimLenBound M n S t := by
    change ((pInit ++ flatRange t fun _ _ => tmStepProg M hR) ++
      progEvalPredBits M.states offQ wQ (by unfold tmMinRegs at hR; omega) rOut rEq rTmp M.accept).length ≤ _
    have hfl1 := flatRange_length_le (tmStepLenBound M n S) t (fun _ _ => tmStepProg (n := n) M hR)
      fun _ _ => hStepSpec.1
    have hfl2 := hAcc.1; have hfl0 := hi.1
    dsimp only [pInit, offQ, offI, wW, wI, wQ] at hfl0 hfl1 hfl2 ⊢
    simp only [tmSimLenBound, List.length_append]; omega
  have hfull : evalCardProg (tmSimProg M hR t) (x, r0) =
      evalCardProg (progEvalPredBits M.states offQ wQ (by unfold tmMinRegs at hR; omega) rOut rEq rTmp M.accept)
        (x, rExec) := by
    change evalCardProg ((pInit ++ flatRange t fun _ _ => tmStepProg M hR) ++
      progEvalPredBits M.states offQ wQ (by unfold tmMinRegs at hR; omega) rOut rEq rTmp M.accept) (x, r0) = _
    rw [evalCardProg_append_ro, evalCardProg_append_ro _ _ _ _ hInitX]
    rw [evalCardProg_append_ro _ _ _ _ hInitX]; exact hExecF.1
  have hrOutEq : (⟨tmMinRegs M n S - 1, by unfold tmMinRegs at hR ⊢; omega⟩ : Fin R) = rOut := Fin.ext (by
    dsimp [rOut, base, offQ, offI, wQ, wI, wW]; unfold tmMinRegs; omega)
  exact ⟨hlen, hro, by rw [hfull]; exact hAcc.2.2.1, by rw [hfull, hrOutEq]; exact hAcc.2.2.2⟩
/-- **Theorem 8 (Explicit Non-Asymptotic TM Simulation):** Any `t`-step, `S`-space `SpaceTM` `M` on `n`-bit
inputs is simulated by a read-only committed-secure oblivious protocol using `tmMinRegs M n S + 8` auxiliary cards
(which is `≤ 3 * S + 2 * Nat.clog 2 (n + 2) + (2 * Nat.clog 2 (M.states + 1) + 19)`). -/
theorem theorem8_tm_to_cardProto (M : SpaceTM) (n S t : ℕ) (hS : 1 ≤ S) :
    let auxCards := tmMinRegs M n S + 8
    auxCards ≤ 3 * S + 2 * Nat.clog 2 (n + 2) + (2 * Nat.clog 2 (M.states + 1) + 19) ∧
    ∃ proto : ObliviousProtocol 2 (2 * n) (2 * auxCards),
      proto.steps ≤ 100 * tmSimLenBound M n S t ∧
      Computes proto encodeInput2Card (tmDecides hS M t) ∧
      CommittedSecure proto encodeInput2Card ∧ IsReadOnly proto encodeInput2Card ∧
      InputScheduleOblivious proto encodeInput2Card ∧ WorkOutputOnly proto := by
  have haux : tmMinRegs M n S + 8 ≤ 3 * S + 2 * Nat.clog 2 (n + 2) + (2 * Nat.clog 2 (M.states + 1) + 19) := by
    have := clog2_succ_le hS; unfold tmMinRegs; omega
  let P := tmSimProg (n := n) (R := tmMinRegs M n S) M (Nat.le_refl _) t
  have hspec := fun x => tmSimProg_spec M (R := tmMinRegs M n S) hS (Nat.le_refl _) t x (fun _ => true)
  have hro := cardProgToProtocol_ro_spec P (hspec (fun _ => false)).2.1 (fun _ => true)
    ⟨tmMinRegs M n S - 1, by unfold tmMinRegs; omega⟩ (tmDecides hS M t) (fun x => (hspec x).2.2.2)
  have hws : 2 * tmMinRegs M n S + 16 = 2 * (tmMinRegs M n S + 8) := by omega
  let proto := castWorkProto hws
    (cardProgToProtocol P (fun _ => true) ⟨tmMinRegs M n S - 1, by unfold tmMinRegs; omega⟩)
  have hc := castWorkProto_spec hws
    (cardProgToProtocol P (fun _ => true) ⟨tmMinRegs M n S - 1, by unfold tmMinRegs; omega⟩)
    encodeInput2Card (tmDecides hS M t)
  exact ⟨haux, proto, le_trans (hc.1.symm ▸ hro.1) (Nat.mul_le_mul_left 100 (hspec (fun _ => false)).1),
    hc.2.1.mpr hro.2.1, hc.2.2.1.mpr hro.2.2.1, hc.2.2.2.1.mpr hro.2.2.2.1,
    hc.2.2.2.2.1.mpr hro.2.2.2.2.1, hc.2.2.2.2.2.1.mpr hro.2.2.2.2.2⟩
/-- Packages `tmSimProg` into `InCardSPTime aux (fun n => 100 * tmSimLenBound M n (s n) (t n)) L`
for any auxiliary-card bound `aux n ≥ tmMinRegs M n (s n) + 8`. -/
private theorem tm_to_cardSP_time (M : SpaceTM) {s t aux : ℕ → ℕ} {L : BoolLang} (hS : ∀ n, 1 ≤ s n)
    (hdec : ∀ n x, tmDecides (hS n) M (t n) x = L n x) (haux : ∀ n, tmMinRegs M n (s n) + 8 ≤ aux n) :
    InCardSPTime aux (fun n => 100 * tmSimLenBound M n (s n) (t n)) L := by
  let R (n : ℕ) := aux n - 8
  have hRge : ∀ n, tmMinRegs M n (s n) ≤ R n := fun n => by have := haux n; dsimp only [R]; omega
  have hRslot : ∀ n, 2 * R n + 16 = 2 * aux n := fun n => by have := haux n; dsimp only [R]; omega
  let proto (n : ℕ) := castWorkProto (hRslot n) (cardProgToProtocol (tmSimProg M (hRge n) (t n)) (fun _ => true)
    ⟨tmMinRegs M n (s n) - 1, by have := hRge n; unfold tmMinRegs at *; omega⟩)
  have hsp : ∀ n, (proto n).steps ≤ 100 * tmSimLenBound M n (s n) (t n) ∧
      Computes (proto n) (encodeInput2CardC (le_refl 2)) (L n) ∧
      CommittedSecure (proto n) (encodeInput2CardC (le_refl 2)) ∧
      IsReadOnly (proto n) (encodeInput2CardC (le_refl 2)) ∧
      InputScheduleOblivious (proto n) (encodeInput2CardC (le_refl 2)) ∧ WorkOutputOnly (proto n) := fun n => by
    have hs := fun x => tmSimProg_spec M (hS n) (hRge n) (t n) x (fun _ => true)
    have hro := cardProgToProtocol_ro_spec (tmSimProg M (hRge n) (t n)) (hs (fun _ => false)).2.1 (fun _ => true)
      ⟨tmMinRegs M n (s n) - 1, by have := hRge n; unfold tmMinRegs at *; omega⟩ (L n)
      (fun x => (hs x).2.2.2.trans (hdec n x))
    have hc := castWorkProto_spec (hRslot n) (cardProgToProtocol (tmSimProg M (hRge n) (t n)) (fun _ => true)
      ⟨tmMinRegs M n (s n) - 1, by have := hRge n; unfold tmMinRegs at *; omega⟩) encodeInput2Card (L n)
    rw [show encodeInput2CardC (m := n) (le_refl 2) = encodeInput2Card from funext encodeInput2CardC_two]
    exact ⟨le_trans (hc.1.symm ▸ hro.1) (Nat.mul_le_mul_left 100 (hs (fun _ => false)).1),
      hc.2.1.mpr hro.2.1, hc.2.2.1.mpr hro.2.2.1, hc.2.2.2.1.mpr hro.2.2.2.1,
      hc.2.2.2.2.1.mpr hro.2.2.2.2.1, hc.2.2.2.2.2.1.mpr hro.2.2.2.2.2⟩
  exact ⟨2, le_refl 2, proto, fun n => (hsp n).1, fun n => (hsp n).2.1, fun n => (hsp n).2.2.1,
    fun n => (hsp n).2.2.2.1, fun n => (hsp n).2.2.2.2.1, fun n => (hsp n).2.2.2.2.2⟩
/-- **Theorem 8 (Time-Parameterized `SPACE-TIME(s, t) ⊆ O(s + log n)-SP[T]`):** Works for arbitrary
(including superpolynomial) time bounds `t` and space bounds `s`. -/
theorem theorem8_space_subset_sp_time {s t : ℕ → ℕ} {L : BoolLang} (hST : InSpaceTime s t L) :
    ∃ (C : ℕ) (M : SpaceTM), InCardSPTime (fun n => 3 * s n + 2 * Nat.clog 2 (n + 2) + C)
      (fun n => 100 * tmSimLenBound M n (s n) (t n)) L := by
  obtain ⟨M, hS, hdec⟩ := hST
  exact ⟨2 * Nat.clog 2 (M.states + 1) + 19, M, tm_to_cardSP_time M hS hdec fun n => by
    have := clog2_succ_le (hS n); unfold tmMinRegs; omega⟩
/-- Polynomial length bound helper for `100 * tmSimLenBound`. -/
private theorem polyBounded_tmSimLen (M : SpaceTM) {s t : ℕ → ℕ} (hS : ∀ n, 1 ≤ s n)
    (hsPoly : PolyBounded s) (htPoly : PolyBounded t) :
    PolyBounded (fun n => 100 * tmSimLenBound M n (s n) (t n)) := by
  have hwW : PolyBounded (fun n => Nat.clog 2 (s n + 1)) := polyBounded_mono hsPoly fun n => clog2_succ_le (hS n)
  have hwI : PolyBounded (fun n => Nat.clog 2 (n + 2)) := polyBounded_clog2_add
  have hStepP : PolyBounded (fun n => tmStepLenBound M n (s n)) := by
    let pA := @polyBounded_add; let pM := @polyBounded_mul; let pC := @polyBounded_const
    let pK := @polyBounded_const_mul; unfold tmStepLenBound
    have h1 := pA (pM polyBounded_id (pA (pK 2 hwI) (pC 3))) (pC 1)
    have h2 := pA (pK 2 hwI) (pC 1); have h3 := pA (pM hsPoly (pA (pK 2 hwW) (pC 2))) (pC 1)
    have h5 := pM hsPoly (pA (pK 2 hwW) (pC 2)); have h6 := pA (pM hsPoly (pA (pK 12 hwW) (pC 15))) hwW
    have h7 := pA (pM (pA polyBounded_id (pC 1)) (pA (pK 12 hwI) (pC 15))) hwI
    exact pA (pA (pA (pA (pA (pA (pA h1 h2) h3) (pC _)) h5) h6) h7) (pC _)
  unfold tmSimLenBound
  exact polyBounded_const_mul 100 (polyBounded_add (polyBounded_add (polyBounded_add (polyBounded_add (polyBounded_add
    hsPoly (polyBounded_const_mul 2 hwW)) (polyBounded_const_mul 2 hwI)) (polyBounded_const _))
    (polyBounded_mul htPoly hStepP)) (polyBounded_const _))
/-- **Theorem 8 (Polynomial-Length `SPACE-TIME(s, poly) ⊆ O(s + log n)-SP` and `O(s)-SP`):**
When `s` and `t` are polynomially bounded (e.g. `DSPACE(log n)` or `P ∩ SPACE(s)`), the compiled protocol
lands directly in polynomial-length `InCardSP`, and in `O(s)-SP` whenever `Nat.clog 2 (n + 2) ≤ s n`. -/
theorem theorem8_spacetime_subset_sp {s t : ℕ → ℕ} {L : BoolLang} (hST : InSpaceTime s t L)
    (hsPoly : PolyBounded s) (htPoly : PolyBounded t) :
    (∃ C : ℕ, InCardSP (fun n => 3 * s n + 2 * Nat.clog 2 (n + 2) + C) L) ∧
    ((∀ n, Nat.clog 2 (n + 2) ≤ s n) → ∃ C : ℕ, InCardSP (fun n => C * s n) L) := by
  obtain ⟨M, hS, hdec⟩ := hST
  obtain ⟨C, M', c, hc, proto, hsteps, hcomp, hsec, hro, hsched, hwo⟩ := theorem8_space_subset_sp_time ⟨M, hS, hdec⟩
  refine ⟨⟨C, c, hc, proto, polyBounded_mono (polyBounded_tmSimLen M' hS hsPoly htPoly) hsteps,
    hcomp, hsec, hro, hsched, hwo⟩, fun hlog => ?_⟩
  let C2 : ℕ := 2 * Nat.clog 2 (M.states + 1) + 24
  obtain ⟨c2, hc2, p2, hs2, hco2, hse2, hro2, hsc2, hwo2⟩ := tm_to_cardSP_time M hS hdec (aux := fun n => C2 * s n)
    fun n => by
      have h1 := clog2_succ_le (hS n); have h2 := hlog n; have h3 := hS n
      have : (2 * Nat.clog 2 (M.states + 1) + 19) * 1 ≤ (2 * Nat.clog 2 (M.states + 1) + 19) * s n :=
        Nat.mul_le_mul_left _ h3
      dsimp only [C2]; unfold tmMinRegs; nlinarith
  exact ⟨C2, c2, hc2, p2, polyBounded_mono (polyBounded_tmSimLen M hS hsPoly htPoly) hs2,
    hco2, hse2, hro2, hsc2, hwo2⟩

end PNP.DvorakKoucky21SpaceAndRWTheorem
