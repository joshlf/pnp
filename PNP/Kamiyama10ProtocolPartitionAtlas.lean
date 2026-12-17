/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Init.Data.Rat.Lemmas
import PNP.Kamiyama10ZeroIntegralityGapTheorem

/-!
# Atlas of Protocol Partition IP, Quasi-Additive LP Duality, & Concrete Witness Separations

This module provides a concise public entry point and machine-checked finite witnesses for
Kamiyama's zero integrality gap theory (`arXiv:1012.5130`, 2010):

1. **Main Theorem Atlas (`Section 1`):**
   - Consolidated signatures for `Theorem 1 [KW90]`, `Theorem 2 [Ueno10]`, `Theorem 3`,
     `Corollary 8`, `Corollary 9` (`LP_relax(PN(T)) = PN(T) = QA(T) = C^P(T)`), and the
     end-to-end De Morgan formula equivalence `L_{U_2}(f) = C^P(T_f) = PN(T_f) = LP_relax = QA`.
2. **Boundary Guards & Basis Separation Witnesses (`Section 2`):**
   - `1×1` base case (`C^P = 1`), `2×1` singleton boundary (`x R₀ = 1` on `R₀ ≠ C_T` with
     `allParts R₀ = []`, confirming parent-existence in `Claim 6`), constant-function guard
     (`constTrueFn`), `AND_2` (`= 2`), `PARITY_2` (`L_{B_2} = 2 < 4 = L_{U_2} = C^P`),
     and `MAJ_3` (`= 5`).
3. **`3×3` Pinwheel Separation (`Section 3`):**
   - Concrete `3×3` 5-color relation `pinRel` separating `KKN_rect_LP = 5` from
     `C^P = PN = LP_relax(PN) = QA = 6`, proving the 5-domino cover admits no flow extension
     `y ≥ 0` and that restricting `ψ ≥ 0` collapses `LP(T)` to `≤ 5`.
-/

set_option autoImplicit false

namespace PNP.Kamiyama10ProtocolPartitionAtlas

open PNP.FMP82FullBasisFormulaCore (B2Form IsMinB2FormulaSize listSum parityFn parity_exact_b2_size)
open PNP.Kamiyama10ProtocolPartitionIPCore
open PNP.Kamiyama10QuasiAdditiveLPDualityCore
open PNP.Kamiyama10ZeroIntegralityGapTheorem

/-! ## Section 1: Public Theorem Re-Exports -/

/-- Re-export of **Theorem 1 (`[KW90]`)**: `C^P(T_f) = L_{U_2}(f)`. -/
theorem thm1_kw90 {n : Nat} (f : (Fin n → Bool) → Bool)
    (h1 : ∃ x, f x = true) (h0 : ∃ y, f y = false) :
    IsMinDMFormulaSize f (protoPartNum (kwRel f h1 h0)) :=
  (protoPartNum_kw_eq_formulaSize f h1 h0).1

/-- Re-export of **Theorem 2 (`[Ueno10]`)**: `QA(T) = C^P(T)`. -/
theorem thm2_ueno10 {nx ny nz : Nat} (T : CommRel nx ny nz) :
    IsMaxQAObj T ((protoPartNum T : Nat) : Rat) :=
  qa_opt_eq_protoPartNum T

/-- Re-export of **Theorem 3 (`Kamiyama 2010`)**: `PN(T) = C^P(T)`. -/
theorem thm3_pn_exact {nx ny nz : Nat} (T : CommRel nx ny nz) :
    IsMinPNObj T (protoPartNum T) :=
  pn_opt_eq_protoPartNum T

/-- Re-export of **Corollary 8 (`Kamiyama 2010`)**: `LP(T)` equals the LP dual of `PN_LP(T)`. -/
theorem cor8_lp_dual_equiv {nx ny nz : Nat} (T : CommRel nx ny nz) (φ : Fin nx × Fin ny → Rat) :
    (∃ ψ, QuasiAdditiveFeasible T φ ψ) ↔ (∃ lam, PNRelaxDualFeasible T φ lam) :=
  lp_equiv_dual_of_pnRelax T φ

/-- Re-export of **Corollary 9 (`Kamiyama 2010`)**: zero integrality gap between `PN(T)` and
its LP relaxation `PN_LP(T)`. -/
theorem cor9_zero_integrality_gap {nx ny nz : Nat} (T : CommRel nx ny nz) :
    IsMinPNObj T (protoPartNum T) ∧ IsMinPNRelaxObj T ((protoPartNum T : Nat) : Rat) ∧
    IsMaxQAObj T ((protoPartNum T : Nat) : Rat) := by
  have h := pnRelax_eq_pn_zero_integrality_gap T; exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- End-to-end chain `L_{U_2}(f) = C^P(T_f) = PN(T_f) = LP_relax(PN(T_f)) = QA(T_f)`. -/
theorem kw_all_bounds {n : Nat} (f : (Fin n → Bool) → Bool)
    (h1 : ∃ x, f x = true) (h0 : ∃ y, f y = false) :
    let T := kwRel f h1 h0; let k := protoPartNum T
    IsMinDMFormulaSize f k ∧ IsMinProtoPart T (Rect.top _ _ T.nx_pos T.ny_pos) k ∧
    IsMinPNObj T k ∧ IsMinPNRelaxObj T ((k : Nat) : Rat) ∧ IsMaxQAObj T ((k : Nat) : Rat) :=
  kw_formulaSize_eq_all_bounds f h1 h0

/-! ## Section 2: Boundary Guards & Boolean Function Witnesses (`1×1`, `2×1`, `AND_2`, `PARITY_2`, `MAJ_3`) -/

/-- Trivial `1×1` communication relation. -/
def rel1x1 : CommRel 1 1 1 := ⟨fun _ _ _ => true, Nat.zero_lt_one, Nat.zero_lt_one, fun _ _ => ⟨0, rfl⟩⟩

/-- Exact `1×1` bounds: `C^P = PN = LP_relax(PN) = QA = 1`. -/
theorem rel1x1_bounds :
    protoPartNum rel1x1 = 1 ∧ IsMinPNObj rel1x1 1 ∧ IsMinPNRelaxObj rel1x1 1 ∧ IsMaxQAObj rel1x1 1 := by
  have h : protoPartNum rel1x1 = 1 := by decide
  have hc := cor9_zero_integrality_gap rel1x1; rw [h] at hc; exact ⟨h, hc.1, hc.2.1, hc.2.2⟩

/-- Minimal `2×1` relation separating row `0` (color `0`) from row `1` (color `1`). -/
def rel2x1 : CommRel 2 1 2 :=
  ⟨fun x _ z => decide (x.val = z.val), Nat.zero_lt_two, Nat.zero_lt_one, fun x _ => ⟨⟨x.val, x.isLt⟩, by simp⟩⟩

/-- Top singleton `(0, 0)` inside `rel2x1`. -/
def rect2x1TopCell : Rect 2 1 := ⟨fun i => decide (i.val = 0), fun _ => true, ⟨0, rfl⟩, ⟨0, rfl⟩⟩

/-- Bottom singleton `(1, 0)` inside `rel2x1`. -/
def rect2x1BotCell : Rect 2 1 := ⟨fun i => decide (i.val = 1), fun _ => true, ⟨1, rfl⟩, ⟨0, rfl⟩⟩

/-- Canonical `2`-leaf tree for `rel2x1` splitting `(0,0)` from `(1,0)`. -/
def tree2x1 : ProtocolTree 2 1 :=
  .split (Rect.top 2 1 Nat.zero_lt_two Nat.zero_lt_one)
    (RectPart.mkRow _ rect2x1TopCell rect2x1BotCell rfl rfl
      (fun i => match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl) (fun i => match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl))
    (.leaf rect2x1TopCell) (.leaf rect2x1BotCell)

/-- `2×1` singleton boundary witness: `rect2x1TopCell ≠ top` has `x = 1` in `treeToPN tree2x1`
yet `allParts rect2x1TopCell = []` (no `RectPart`), validating repaired `Claim 6`. -/
theorem rel2x1_singleton_no_splits :
    rect2x1TopCell ≠ Rect.top 2 1 Nat.zero_lt_two Nat.zero_lt_one ∧
    allParts rect2x1TopCell = [] ∧ (RectPart rect2x1TopCell → False) ∧
    let (x, y) := treeToPN tree2x1
    PNFeasible rel2x1 x y ∧ x rect2x1TopCell = 1 ∧ protoPartNum rel2x1 = 2 := by
  have hvalid : tree2x1.IsValidFor rel2x1 (Rect.top 2 1 Nat.zero_lt_two Nat.zero_lt_one) :=
    (tree2x1.isValidForBool_eq_true_iff rel2x1 _).mp (by decide)
  have hall : allParts rect2x1TopCell = [] := by decide
  have hempty : RectPart rect2x1TopCell → False := fun P => by have h := mem_allParts P; rw [hall] at h; cases h
  have hpn := protocolTree_to_pnFeasible rel2x1 tree2x1 hvalid
  exact ⟨by decide, hall, hempty, hpn.1, by decide, by decide⟩

/-- Constant `true` Boolean function (`n` variables). -/
def constTrueFn (n : Nat) : (Fin n → Bool) → Bool := fun _ => true

/-- Domain guard: `constTrueFn n` has no false inputs, so `kwRel` rejects constant functions. -/
theorem constTrueFn_no_false_input (n : Nat) :
    zerosList (constTrueFn n) = [] ∧ ¬ ∃ y, constTrueFn n y = false :=
  ⟨by unfold zerosList; exact List.filter_eq_nil_iff.mpr (fun _ _ => by simp [constTrueFn]),
   fun ⟨_, hy⟩ => by cases hy⟩

/-- Two-variable conjunction `AND_2`. -/
def and2Fn : (Fin 2 → Bool) → Bool := fun x => x 0 && x 1

private theorem and2_ex1 : ∃ x, and2Fn x = true := ⟨fun _ => true, rfl⟩
private theorem and2_ex0 : ∃ y, and2Fn y = false := ⟨fun _ => false, rfl⟩

/-- Exact bounds for `AND_2`: `L_{U_2}(AND_2) = C^P = PN = LP_relax = QA = 2`. -/
theorem and2_exact_bounds :
    let T := kwRel and2Fn and2_ex1 and2_ex0
    IsMinDMFormulaSize and2Fn 2 ∧ IsMinProtoPart T (Rect.top _ _ T.nx_pos T.ny_pos) 2 ∧
    IsMinPNObj T 2 ∧ IsMinPNRelaxObj T 2 ∧ IsMaxQAObj T 2 := by
  have hpp : protoPartNum (kwRel and2Fn and2_ex1 and2_ex0) = 2 := by decide
  have h := kw_all_bounds and2Fn and2_ex1 and2_ex0; dsimp only at h; rw [hpp] at h; exact h

private theorem parity2_ex1 : ∃ x, parityFn 2 x = true := ⟨fun i => decide (i.val = 0), by decide⟩
private theorem parity2_ex0 : ∃ y, parityFn 2 y = false := ⟨fun _ => false, by decide⟩

/-- Basis separation on `PARITY_2`: unrestricted basis `B_2` achieves formula size `2`,
strictly smaller than `L_{U_2}(PARITY_2) = C^P = PN = LP_relax = QA = 4` over De Morgan `U_2`. -/
theorem parity2_b2_vs_u2_separation :
    let T := kwRel (parityFn 2) parity2_ex1 parity2_ex0
    IsMinB2FormulaSize (parityFn 2) 2 ∧ IsMinDMFormulaSize (parityFn 2) 4 ∧
    IsMinProtoPart T (Rect.top _ _ T.nx_pos T.ny_pos) 4 ∧
    IsMinPNObj T 4 ∧ IsMinPNRelaxObj T 4 ∧ IsMaxQAObj T 4 := by
  have hpp : protoPartNum (kwRel (parityFn 2) parity2_ex1 parity2_ex0) = 4 := by decide
  have hu2 := kw_all_bounds (parityFn 2) parity2_ex1 parity2_ex0; dsimp only at hu2; rw [hpp] at hu2
  exact ⟨parity_exact_b2_size 2, hu2⟩

/-- Three-variable majority `MAJ_3`. -/
def maj3Fn : (Fin 3 → Bool) → Bool := fun x => (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 2)

private theorem maj3_ex1 : ∃ x, maj3Fn x = true := ⟨fun _ => true, rfl⟩
private theorem maj3_ex0 : ∃ y, maj3Fn y = false := ⟨fun _ => false, rfl⟩

/-- Optimal 5-leaf De Morgan formula computing `MAJ_3`. -/
def maj3Form : DMFormula 3 :=
  .or (.and (.lit 0 false) (.or (.lit 1 false) (.lit 2 false))) (.and (.lit 1 false) (.lit 2 false))

private theorem maj3Form_eval (x : Fin 3 → Bool) : maj3Form.eval x = maj3Fn x := by
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;>
    simp [maj3Form, DMFormula.eval, maj3Fn, h0, h1, h2]

private abbrev maj3Rel := kwRel maj3Fn maj3_ex1 maj3_ex0

private def w2Rows : List (Fin (onesList maj3Fn).length) :=
  (List.finRange _).filter fun i => let v := (onesList maj3Fn)[i]; !(v 0 && v 1 && v 2)

private def w1Cols : List (Fin (zerosList maj3Fn).length) :=
  (List.finRange _).filter fun j => let w := (zerosList maj3Fn)[j]; w 0 || w 1 || w 2

private def muMaj3 (R : Rect (onesList maj3Fn).length (zerosList maj3Fn).length) : Int :=
  if maj3Rel.isMonoBool R then 1
  else
    let rc := w2Rows.countP R.rows; let cc := w1Cols.countP R.cols
    if rc == 3 && cc == 3 then 5
    else if (rc == 3 && cc == 2) || (rc == 2 && cc == 3) then 3 else 2

private theorem muMaj3_ge2 {R : Rect (onesList maj3Fn).length (zerosList maj3Fn).length}
    (hnm : ¬ maj3Rel.IsMono R) : 2 ≤ muMaj3 R := by
  have hbf : maj3Rel.isMonoBool R = false :=
    Bool.eq_false_iff.mpr fun hb => hnm ((maj3Rel.isMonoBool_eq_true_iff R).mp hb)
  unfold muMaj3; dsimp only; simp only [hbf, Bool.false_eq_true, ↓reduceIte]
  by_cases h1 : (w2Rows.countP R.rows == 3 && w1Cols.countP R.cols == 3) = true
  · simp [h1]
  · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : ((w2Rows.countP R.rows == 3 && w1Cols.countP R.cols == 2) ||
        (w2Rows.countP R.rows == 2 && w1Cols.countP R.cols == 3)) = true <;> simp [h2]

private theorem muMaj3_pos (R : Rect (onesList maj3Fn).length (zerosList maj3Fn).length) : 1 ≤ muMaj3 R := by
  by_cases h0 : maj3Rel.IsMono R
  · simp [muMaj3, (maj3Rel.isMonoBool_eq_true_iff R).mpr h0]
  · have := muMaj3_ge2 h0; omega

private theorem muMaj3_ge3 {R : Rect (onesList maj3Fn).length (zerosList maj3Fn).length} (hnm : ¬ maj3Rel.IsMono R)
    (h : (w2Rows.countP R.rows = 3 ∧ w1Cols.countP R.cols = 2) ∨
      (w2Rows.countP R.rows = 2 ∧ w1Cols.countP R.cols = 3)) : 3 ≤ muMaj3 R := by
  have hbf : maj3Rel.isMonoBool R = false :=
    Bool.eq_false_iff.mpr fun hb => hnm ((maj3Rel.isMonoBool_eq_true_iff R).mp hb)
  unfold muMaj3; simp only [hbf, Bool.false_eq_true, ↓reduceIte]; rcases h with ⟨hr, hc⟩ | ⟨hr, hc⟩ <;> simp [hr, hc]

private theorem muMaj3_eq5 {R : Rect (onesList maj3Fn).length (zerosList maj3Fn).length} (hnm : ¬ maj3Rel.IsMono R)
    (hr : w2Rows.countP R.rows = 3) (hc : w1Cols.countP R.cols = 3) : muMaj3 R = 5 := by
  have hbf : maj3Rel.isMonoBool R = false :=
    Bool.eq_false_iff.mpr fun hb => hnm ((maj3Rel.isMonoBool_eq_true_iff R).mp hb)
  unfold muMaj3; simp [hbf, hr, hc]

private theorem muMaj3_not_mono_rc3_cc1 {R : Rect (onesList maj3Fn).length (zerosList maj3Fn).length}
    (hrc : w2Rows.countP R.rows = 3) (hcc : 1 ≤ w1Cols.countP R.cols) : ¬ maj3Rel.IsMono R := by
  have hall := forall_of_countP_eq (hrc.trans (by decide : w2Rows.length = 3).symm)
  rcases exists_of_countP_pos hcc with ⟨j, hj, hRj⟩
  have hchk : w1Cols.all (fun j => (List.finRange 3).all fun k =>
      w2Rows.any fun i => !maj3Rel.rel i j k) = true := by decide
  rintro ⟨k, hk⟩
  rcases List.any_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hchk j hj)
    k (List.mem_finRange k)) with ⟨i, hi, hbad⟩
  have hm := hk i j (by simp [Rect.memCell, hall i hi, hRj]); simp [hm] at hbad

private theorem muMaj3_not_mono_cc3_rc1 {R : Rect (onesList maj3Fn).length (zerosList maj3Fn).length}
    (hcc : w1Cols.countP R.cols = 3) (hrc : 1 ≤ w2Rows.countP R.rows) : ¬ maj3Rel.IsMono R := by
  have hall := forall_of_countP_eq (hcc.trans (by decide : w1Cols.length = 3).symm)
  rcases exists_of_countP_pos hrc with ⟨i, hi, hRi⟩
  have hchk : w2Rows.all (fun i => (List.finRange 3).all fun k =>
      w1Cols.any fun j => !maj3Rel.rel i j k) = true := by decide
  rintro ⟨k, hk⟩
  rcases List.any_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hchk i hi)
    k (List.mem_finRange k)) with ⟨j, hj, hbad⟩
  have hm := hk i j (by simp [Rect.memCell, hRi, hall j hj]); simp [hm] at hbad

private theorem maj3_step_5 {a b : Nat} {mA mB : Int} (hab : a + b = 3) (hpA : 1 ≤ mA) (hpB : 1 ≤ mB)
    (h2A : 1 ≤ a → 2 ≤ mA) (h2B : 1 ≤ b → 2 ≤ mB) (h3A : a = 2 → 3 ≤ mA) (h3B : b = 2 → 3 ≤ mB)
    (h5A : a = 3 → mA = 5) (h5B : b = 3 → mB = 5) : 5 ≤ mA + mB := by omega

private theorem maj3_step_3 {a b : Nat} {mA mB : Int} (hab : a + b = 2) (hpA : 1 ≤ mA) (hpB : 1 ≤ mB)
    (h2B : 1 ≤ b → 2 ≤ mB) (h3A : a = 2 → 3 ≤ mA) (h3B : b = 2 → 3 ≤ mB) : 3 ≤ mA + mB := by omega

private theorem maj3_rc3_cc2_row_ge3 {R : Rect (onesList maj3Fn).length (zerosList maj3Fn).length}
    (P : RectPart R) (hrc : w2Rows.countP R.rows = 3) (hcc : w1Cols.countP R.cols = 2)
    (hc1 : P.fst.cols = R.cols) (hc2 : P.snd.cols = R.cols) : 3 ≤ muMaj3 P.fst + muMaj3 P.snd := by
  have hlen : w2Rows.length = 3 := by decide
  have hw1_nd : w1Cols.Nodup := (List.nodup_finRange _).filter _
  rcases exists_two_of_countP_ge_two hw1_nd (p := R.cols) (by omega) with ⟨j₁, hj1, j₂, hj2, hjne, hRj1, hRj2⟩
  have hchk : w1Cols.all (fun a => w1Cols.all fun b => decide (a = b) || w2Rows.any fun i =>
      (List.finRange 3).all fun k => !maj3Rel.rel i a k || !maj3Rel.rel i b k) = true := by decide
  have hab := List.all_eq_true.mp (List.all_eq_true.mp hchk j₁ hj1) j₂ hj2
  rw [decide_eq_false hjne, Bool.false_or] at hab
  rcases List.any_eq_true.mp hab with ⟨i, hi, hbad⟩
  have hmemR : R.memCell (i, j₁) = true := by
    simp [Rect.memCell, forall_of_countP_eq (hrc.trans hlen.symm) i hi, hRj1]
  have hbad_m : ∀ U : Rect _ _, U.cols = R.cols → U.rows i = true → ¬ maj3Rel.IsMono U :=
    fun U hUc hUr ⟨k, hk⟩ => by
      have hm1 := hk i j₁ (by simp [Rect.memCell, hUr, hUc, hRj1])
      have hm2 := hk i j₂ (by simp [Rect.memCell, hUr, hUc, hRj2])
      have hk0 := List.all_eq_true.mp hbad k (List.mem_finRange k); simp [hm1, hm2] at hk0
  have hp1 := muMaj3_pos P.fst; have hp2 := muMaj3_pos P.snd
  rcases (P.memCell_iff (i, j₁)).mp hmemR with h1 | h2
  · simp only [Rect.memCell, Bool.and_eq_true] at h1; have := muMaj3_ge2 (hbad_m P.fst hc1 h1.1); omega
  · simp only [Rect.memCell, Bool.and_eq_true] at h2; have := muMaj3_ge2 (hbad_m P.snd hc2 h2.1); omega

private theorem maj3_cc3_rc2_col_ge3 {R : Rect (onesList maj3Fn).length (zerosList maj3Fn).length}
    (P : RectPart R) (hcc : w1Cols.countP R.cols = 3) (hrc : w2Rows.countP R.rows = 2)
    (hr1 : P.fst.rows = R.rows) (hr2 : P.snd.rows = R.rows) : 3 ≤ muMaj3 P.fst + muMaj3 P.snd := by
  have hlen : w1Cols.length = 3 := by decide
  have hw2_nd : w2Rows.Nodup := (List.nodup_finRange _).filter _
  rcases exists_two_of_countP_ge_two hw2_nd (p := R.rows) (by omega) with ⟨i₁, hi1, i₂, hi2, hine, hRi1, hRi2⟩
  have hchk : w2Rows.all (fun a => w2Rows.all fun b => decide (a = b) || w1Cols.any fun j =>
      (List.finRange 3).all fun k => !maj3Rel.rel a j k || !maj3Rel.rel b j k) = true := by decide
  have hab := List.all_eq_true.mp (List.all_eq_true.mp hchk i₁ hi1) i₂ hi2
  rw [decide_eq_false hine, Bool.false_or] at hab
  rcases List.any_eq_true.mp hab with ⟨j, hj, hbad⟩
  have hmemR : R.memCell (i₁, j) = true := by
    simp [Rect.memCell, hRi1, forall_of_countP_eq (hcc.trans hlen.symm) j hj]
  have hbad_m : ∀ U : Rect _ _, U.rows = R.rows → U.cols j = true → ¬ maj3Rel.IsMono U :=
    fun U hUr hUc ⟨k, hk⟩ => by
      have hm1 := hk i₁ j (by simp [Rect.memCell, hUr, hRi1, hUc])
      have hm2 := hk i₂ j (by simp [Rect.memCell, hUr, hRi2, hUc])
      have hk0 := List.all_eq_true.mp hbad k (List.mem_finRange k); simp [hm1, hm2] at hk0
  have hp1 := muMaj3_pos P.fst; have hp2 := muMaj3_pos P.snd
  rcases (P.memCell_iff (i₁, j)).mp hmemR with h1 | h2
  · simp only [Rect.memCell, Bool.and_eq_true] at h1; have := muMaj3_ge2 (hbad_m P.fst hr1 h1.2); omega
  · simp only [Rect.memCell, Bool.and_eq_true] at h2; have := muMaj3_ge2 (hbad_m P.snd hr2 h2.2); omega

private theorem muMaj3_subadditive : IsSubadditiveIntMeasure maj3Rel muMaj3 := by
  refine ⟨fun R hm => ?_, fun R P => ?_⟩
  · unfold muMaj3; simp [(maj3Rel.isMonoBool_eq_true_iff R).mpr hm]
  · have hp1 := muMaj3_pos P.fst; have hp2 := muMaj3_pos P.snd
    have hsplit : (w2Rows.countP R.rows = w2Rows.countP P.fst.rows + w2Rows.countP P.snd.rows ∧
        P.fst.cols = R.cols ∧ P.snd.cols = R.cols) ∨
        (w1Cols.countP R.cols = w1Cols.countP P.fst.cols + w1Cols.countP P.snd.cols ∧
        P.fst.rows = R.rows ∧ P.snd.rows = R.rows) := by
      rcases P.isSplit with ⟨hc1, hc2, hcov, hdisj, _⟩ | ⟨hr1, hr2, hcov, hdisj, _⟩
      · exact Or.inl ⟨countP_add_disj w2Rows R.rows P.fst.rows P.snd.rows hcov hdisj, hc1, hc2⟩
      · exact Or.inr ⟨countP_add_disj w1Cols R.cols P.fst.cols P.snd.cols hcov hdisj, hr1, hr2⟩
    by_cases hmR : maj3Rel.isMonoBool R = true
    · have h1 : muMaj3 R = 1 := by unfold muMaj3; simp [hmR]
      omega
    · have hmRf : maj3Rel.isMonoBool R = false := Bool.eq_false_iff.mpr hmR
      by_cases h5 : w2Rows.countP R.rows = 3 ∧ w1Cols.countP R.cols = 3
      · have hmu5 : muMaj3 R = 5 := by unfold muMaj3; simp [hmRf, h5.1, h5.2]
        rcases hsplit with ⟨hs, hc1, hc2⟩ | ⟨hs, hr1, hr2⟩
        · have hc1' : w1Cols.countP P.fst.cols = 3 := hc1 ▸ h5.2
          have hc2' : w1Cols.countP P.snd.cols = 3 := hc2 ▸ h5.2
          rw [hmu5]; exact maj3_step_5 (by rw [← hs, h5.1]) hp1 hp2
            (fun h => muMaj3_ge2 (muMaj3_not_mono_cc3_rc1 hc1' h))
            (fun h => muMaj3_ge2 (muMaj3_not_mono_cc3_rc1 hc2' h))
            (fun h => muMaj3_ge3 (muMaj3_not_mono_cc3_rc1 hc1' (by omega)) (Or.inr ⟨h, hc1'⟩))
            (fun h => muMaj3_ge3 (muMaj3_not_mono_cc3_rc1 hc2' (by omega)) (Or.inr ⟨h, hc2'⟩))
            (fun h => muMaj3_eq5 (muMaj3_not_mono_cc3_rc1 hc1' (by omega)) h hc1')
            (fun h => muMaj3_eq5 (muMaj3_not_mono_cc3_rc1 hc2' (by omega)) h hc2')
        · have hr1' : w2Rows.countP P.fst.rows = 3 := hr1 ▸ h5.1
          have hr2' : w2Rows.countP P.snd.rows = 3 := hr2 ▸ h5.1
          rw [hmu5]; exact maj3_step_5 (by rw [← hs, h5.2]) hp1 hp2
            (fun h => muMaj3_ge2 (muMaj3_not_mono_rc3_cc1 hr1' h))
            (fun h => muMaj3_ge2 (muMaj3_not_mono_rc3_cc1 hr2' h))
            (fun h => muMaj3_ge3 (muMaj3_not_mono_rc3_cc1 hr1' (by omega)) (Or.inl ⟨hr1', h⟩))
            (fun h => muMaj3_ge3 (muMaj3_not_mono_rc3_cc1 hr2' (by omega)) (Or.inl ⟨hr2', h⟩))
            (fun h => muMaj3_eq5 (muMaj3_not_mono_rc3_cc1 hr1' (by omega)) hr1' h)
            (fun h => muMaj3_eq5 (muMaj3_not_mono_rc3_cc1 hr2' (by omega)) hr2' h)
      · by_cases h3a : w2Rows.countP R.rows = 3 ∧ w1Cols.countP R.cols = 2
        · have hmu3 : muMaj3 R = 3 := by unfold muMaj3; simp [hmRf, h3a.1, h3a.2]
          rcases hsplit with ⟨_, hc1, hc2⟩ | ⟨hs, hr1, hr2⟩
          · rw [hmu3]; exact maj3_rc3_cc2_row_ge3 P h3a.1 h3a.2 hc1 hc2
          · have hr1' : w2Rows.countP P.fst.rows = 3 := hr1 ▸ h3a.1
            have hr2' : w2Rows.countP P.snd.rows = 3 := hr2 ▸ h3a.1
            rw [hmu3]; exact maj3_step_3 (by rw [← hs, h3a.2]) hp1 hp2
              (fun h => muMaj3_ge2 (muMaj3_not_mono_rc3_cc1 hr2' h))
              (fun h => muMaj3_ge3 (muMaj3_not_mono_rc3_cc1 hr1' (by omega)) (Or.inl ⟨hr1', h⟩))
              (fun h => muMaj3_ge3 (muMaj3_not_mono_rc3_cc1 hr2' (by omega)) (Or.inl ⟨hr2', h⟩))
        · by_cases h3b : w2Rows.countP R.rows = 2 ∧ w1Cols.countP R.cols = 3
          · have hmu3 : muMaj3 R = 3 := by unfold muMaj3; simp [hmRf, h3b.1, h3b.2]
            rcases hsplit with ⟨hs, hc1, hc2⟩ | ⟨_, hr1, hr2⟩
            · have hc1' : w1Cols.countP P.fst.cols = 3 := hc1 ▸ h3b.2
              have hc2' : w1Cols.countP P.snd.cols = 3 := hc2 ▸ h3b.2
              rw [hmu3]; exact maj3_step_3 (by rw [← hs, h3b.1]) hp1 hp2
                (fun h => muMaj3_ge2 (muMaj3_not_mono_cc3_rc1 hc2' h))
                (fun h => muMaj3_ge3 (muMaj3_not_mono_cc3_rc1 hc1' (by omega)) (Or.inr ⟨h, hc1'⟩))
                (fun h => muMaj3_ge3 (muMaj3_not_mono_cc3_rc1 hc2' (by omega)) (Or.inr ⟨h, hc2'⟩))
            · rw [hmu3]; exact maj3_cc3_rc2_col_ge3 P h3b.2 h3b.1 hr1 hr2
          · have hmu2 : muMaj3 R = 2 := by
              unfold muMaj3; simp only [hmRf, Bool.false_eq_true, ↓reduceIte]
              cases c1 : w2Rows.countP R.rows == 3 <;> cases c2 : w1Cols.countP R.cols == 3 <;>
                cases c3 : w2Rows.countP R.rows == 2 <;> cases c4 : w1Cols.countP R.cols == 2 <;> simp_all
            omega

/-- Exact `MAJ_3` bounds (`4×4` KW matrix): `L_{U_2}(MAJ_3) = C^P = PN = LP_relax(PN) = QA = 5`. -/
theorem maj3_exact_bounds :
    let T := kwRel maj3Fn maj3_ex1 maj3_ex0
    IsMinDMFormulaSize maj3Fn 5 ∧ IsMinProtoPart T (Rect.top _ _ T.nx_pos T.ny_pos) 5 ∧
    IsMinPNObj T 5 ∧ IsMinPNRelaxObj T 5 ∧ IsMaxQAObj T 5 := by
  have hle5 : protoPartNum maj3Rel ≤ 5 := (thm1_kw90 maj3Fn maj3_ex1 maj3_ex0).2 maj3Form (funext maj3Form_eval)
  have hge5 : 5 ≤ protoPartNum maj3Rel := by
    have htop : muMaj3 (Rect.top _ _ maj3Rel.nx_pos maj3Rel.ny_pos) = 5 := by decide
    have hqao : qaObj maj3Rel (phiOfMeasure maj3Rel muMaj3) = (5 : Rat) := by rw [qaObj_phiOfMeasure, htop]; rfl
    obtain ⟨x, y, hp, hle⟩ := (pnRelax_eq_protoPartNum maj3Rel).1
    have h := qa_obj_le_pnRelax_obj hp (qaFeasible_of_subadditiveIntMeasure muMaj3_subadditive); rw [hqao] at h
    exact Rat.natCast_le_natCast.mp (Rat.le_trans h hle)
  have hall := kw_all_bounds maj3Fn maj3_ex1 maj3_ex0
  dsimp only at hall; rw [Nat.le_antisymm hle5 hge5] at hall; exact hall

/-! ## Section 3: Concrete `3×3` 5-Color Pinwheel `pinRel` (`KKN = 5 < 6 = C^P = PN = LP_relax = QA`) -/

/-- `3×3` 5-color pinwheel communication matrix: `[0, 0, 1] / [3, 4, 1] / [3, 2, 2]`. -/
def pinGrid (x y : Fin 3) : Fin 5 := match x.val, y.val with
  | 0, 0 => 0 | 0, 1 => 0 | 0, 2 => 1 | 1, 0 => 3 | 1, 1 => 4 | 1, 2 => 1
  | 2, 0 => 3 | 2, 1 => 2 | _, _ => 2

/-- Communication relation induced by `pinGrid`. -/
def pinRel : CommRel 3 3 5 :=
  ⟨fun x y z => decide (pinGrid x y = z), Nat.zero_lt_succ 2, Nat.zero_lt_succ 2, fun x y => ⟨pinGrid x y, by simp⟩⟩

private def mask3 (b₀ b₁ b₂ : Bool) : Fin 3 → Bool := fun i =>
  match i.val with | 0 => b₀ | 1 => b₁ | _ => b₂

private def mkRect3 (r₀ r₁ r₂ c₀ c₁ c₂ : Bool)
    (hr : ∃ i : Fin 3, mask3 r₀ r₁ r₂ i = true) (hc : ∃ j : Fin 3, mask3 c₀ c₁ c₂ j = true) : Rect 3 3 :=
  ⟨mask3 r₀ r₁ r₂, mask3 c₀ c₁ c₂, hr, hc⟩

private def pinR0 := mkRect3 true false false true true true ⟨0, rfl⟩ ⟨0, rfl⟩
private def pinR0_01 := mkRect3 true false false true true false ⟨0, rfl⟩ ⟨0, rfl⟩
private def pinR0_2 := mkRect3 true false false false false true ⟨0, rfl⟩ ⟨2, rfl⟩
private def pinR12 := mkRect3 false true true true true true ⟨1, rfl⟩ ⟨0, rfl⟩
private def pinR12_0 := mkRect3 false true true true false false ⟨1, rfl⟩ ⟨0, rfl⟩
private def pinR12_12 := mkRect3 false true true false true true ⟨1, rfl⟩ ⟨1, rfl⟩
private def pinR1_12 := mkRect3 false true false false true true ⟨1, rfl⟩ ⟨1, rfl⟩
private def pinR2_12 := mkRect3 false false true false true true ⟨2, rfl⟩ ⟨1, rfl⟩
private def pinR1_1 := mkRect3 false true false false true false ⟨1, rfl⟩ ⟨1, rfl⟩
private def pinR1_2 := mkRect3 false true false false false true ⟨1, rfl⟩ ⟨2, rfl⟩
private def pinD1 := mkRect3 true true false false false true ⟨0, rfl⟩ ⟨2, rfl⟩

private theorem allTrue3 : mask3 true true true = fun _ => true :=
  funext fun i => match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl

private theorem split3 {a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ : Bool} (h0 : a₀ = (b₀ || c₀))
    (h1 : a₁ = (b₁ || c₁)) (h2 : a₂ = (b₂ || c₂)) :
    ∀ i : Fin 3, mask3 a₀ a₁ a₂ i = (mask3 b₀ b₁ b₂ i || mask3 c₀ c₁ c₂ i)
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2

private theorem disj3 {b₀ b₁ b₂ c₀ c₁ c₂ : Bool} (h0 : !(b₀ && c₀) = true) (h1 : !(b₁ && c₁) = true)
    (h2 : !(b₂ && c₂) = true) : ∀ i : Fin 3, !(mask3 b₀ b₁ b₂ i && mask3 c₀ c₁ c₂ i) = true
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2

/-- Explicit 6-leaf recursive monochromatic partition tree for `pinRel`. -/
def pinTree : ProtocolTree 3 3 :=
  .split (Rect.top 3 3 (Nat.zero_lt_succ 2) (Nat.zero_lt_succ 2))
    (RectPart.mkRow _ pinR0 pinR12 allTrue3 allTrue3
      (fun i => match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl) (disj3 rfl rfl rfl))
    (.split pinR0 (RectPart.mkCol _ pinR0_01 pinR0_2 rfl rfl (split3 rfl rfl rfl) (disj3 rfl rfl rfl))
      (.leaf pinR0_01) (.leaf pinR0_2))
    (.split pinR12 (RectPart.mkCol _ pinR12_0 pinR12_12 rfl rfl (split3 rfl rfl rfl) (disj3 rfl rfl rfl))
      (.leaf pinR12_0)
      (.split pinR12_12 (RectPart.mkRow _ pinR1_12 pinR2_12 rfl rfl (split3 rfl rfl rfl) (disj3 rfl rfl rfl))
        (.split pinR1_12 (RectPart.mkCol _ pinR1_1 pinR1_2 rfl rfl (split3 rfl rfl rfl) (disj3 rfl rfl rfl))
          (.leaf pinR1_1) (.leaf pinR1_2))
        (.leaf pinR2_12)))

/-- Closed-form integer subadditive measure witnessing `QA(pinRel) ≥ 6`. -/
def muPin (R : Rect 3 3) : Int :=
  if pinRel.isMonoBool R then 1
  else
    let rc := (List.finRange 3).countP R.rows; let cc := (List.finRange 3).countP R.cols
    if rc == 3 && cc == 3 then 6 else if rc + cc == 5 then 4 else if rc == 2 && cc == 2 then 3 else 2

private theorem muPin_subadditive : IsSubadditiveIntMeasure pinRel muPin := by
  refine ⟨fun R hm => ?_, fun R P => ?_⟩
  · unfold muPin; simp [(pinRel.isMonoBool_eq_true_iff R).mpr hm]
  · have hchk : (allRects 3 3).all (fun R => (allParts R).all (fun P =>
        decide (muPin R ≤ muPin P.fst + muPin P.snd))) = true := by decide
    exact decide_eq_true_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hchk R (mem_allRects R)) P (mem_allParts P))

private def pinDominoCoverNat (R : Rect 3 3) : Nat :=
  if R = pinR0_01 ∨ R = pinD1 ∨ R = pinR12_0 ∨ R = pinR2_12 ∨ R = pinR1_1 then 1 else 0

/-- Disjoint 5-domino monochromatic cover of `pinRel` (`(1)` holds with value `5`, no `y ≥ 0` satisfies `(2)`). -/
def pinDominoCover (R : Rect 3 3) : Rat := ((pinDominoCoverNat R : Nat) : Rat)

private def pinCornerWeightsNat (c : Fin 3 × Fin 3) : Nat :=
  if c = (0, 0) ∨ c = (0, 2) ∨ c = (1, 1) ∨ c = (2, 0) ∨ c = (2, 2) then 1 else 0

/-- Classical KKN dual weight `1` on the 5 mutually incompatible cells `(0,0),(0,2),(1,1),(2,0),(2,2)`. -/
def pinCornerWeights (c : Fin 3 × Fin 3) : Rat := ((pinCornerWeightsNat c : Nat) : Rat)

/-- Full pinwheel separation theorem: `KKN_rect_LP(pinRel) = 5 < 6 = C^P = PN = LP_relax(PN) = QA`,
`pinDominoCover` admits NO `y ≥ 0` satisfying `(2)`, and `ψ ≥ 0` collapses `LP(pinRel)` to `≤ 5`. -/
theorem pinwheel_kkn_vs_qa_separation :
    protoPartNum pinRel = 6 ∧
    IsMinProtoPart pinRel (Rect.top 3 3 (Nat.zero_lt_succ 2) (Nat.zero_lt_succ 2)) 6 ∧
    IsMinPNObj pinRel 6 ∧ IsMinPNRelaxObj pinRel 6 ∧ IsMaxQAObj pinRel 6 ∧
    KKNPartitionCoverFeasible pinRel pinDominoCover ∧ KKNDualFeasible pinRel pinCornerWeights ∧
    pnRelaxObj pinRel pinDominoCover = 5 ∧ qaObj pinRel pinCornerWeights = 5 ∧
    (¬ ∃ y, PNRelaxFeasible pinRel pinDominoCover y) ∧
    (∀ φ ψ, QuasiAdditiveFeasible pinRel φ ψ → (∀ c R, 0 ≤ ψ c R) → qaObj pinRel φ ≤ 5) := by
  have hvalid : pinTree.IsValidFor pinRel (Rect.top 3 3 (Nat.zero_lt_succ 2) (Nat.zero_lt_succ 2)) :=
    (pinTree.isValidForBool_eq_true_iff pinRel _).mp (by decide)
  have htop : muPin (Rect.top 3 3 (Nat.zero_lt_succ 2) (Nat.zero_lt_succ 2)) = 6 := by decide
  have hcert := exact_cert_of_subadditiveIntMeasure_and_tree muPin_subadditive htop hvalid (by decide)
  have hdom_part : KKNPartitionCoverFeasible pinRel pinDominoCover := by
    refine ⟨fun _ => Rat.natCast_nonneg, fun c => ?_⟩
    have hchk : (allCells 3 3).all (fun c => decide (listSum (allMonoRects pinRel)
        (fun R => if R.memCell c then pinDominoCoverNat R else 0) = 1)) = true := by decide
    have h1 := congrArg (fun n : Nat => (n : Rat)) (decide_eq_true_eq.mp (List.all_eq_true.mp hchk c (mem_allCells c)))
    rw [ratListSum_natCast] at h1
    exact (ratListSum_congr fun R _ => by cases R.memCell c <;> rfl).trans h1
  have hcorn_dual : KKNDualFeasible pinRel pinCornerWeights := by
    refine ⟨fun _ => Rat.natCast_nonneg, fun R hm => ?_⟩
    have hchk : (allRects 3 3).all (fun R => !pinRel.isMonoBool R ||
        decide (listSum (allCells 3 3) (fun c => if R.memCell c then pinCornerWeightsNat c else 0) ≤ 1)) =
        true := by decide
    have hnat := List.all_eq_true.mp hchk R (mem_allRects R)
    simp only [(pinRel.isMonoBool_eq_true_iff R).mpr hm, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hnat
    have h1 := Rat.natCast_le_natCast.mpr hnat
    rw [ratListSum_natCast] at h1
    rw [ratListSum_congr (g := fun c => ((if R.memCell c then pinCornerWeightsNat c else 0 : Nat) : Rat))
      fun c _ => by cases R.memCell c <;> rfl]; exact h1
  have hdom_obj : pnRelaxObj pinRel pinDominoCover = 5 := by
    have hnat : listSum (allMonoRects pinRel) pinDominoCoverNat = 5 := by decide
    change ratListSum (allMonoRects pinRel) (fun R => ((pinDominoCoverNat R : Nat) : Rat)) = ((5 : Nat) : Rat)
    rw [← ratListSum_natCast, hnat]
  have hcorn_obj : qaObj pinRel pinCornerWeights = 5 := by
    have hnat : listSum (allCells 3 3) pinCornerWeightsNat = 5 := by decide
    change ratListSum (allCells 3 3) (fun c => ((pinCornerWeightsNat c : Nat) : Rat)) = ((5 : Nat) : Rat)
    rw [← ratListSum_natCast, hnat]
  have hno_y : ¬ ∃ y, PNRelaxFeasible pinRel pinDominoCover y := by
    refine pnRelax_infeasible_of_qa_gt (qaFeasible_of_subadditiveIntMeasure muPin_subadditive) ?_
    have hqao : qaObj pinRel (phiOfMeasure pinRel muPin) = 6 := by rw [qaObj_phiOfMeasure, htop]; rfl
    rw [hdom_obj, hqao]; exact Rat.natCast_lt_natCast.mpr (by decide : 5 < 6)
  exact ⟨hcert.1, hcert.2.1, hcert.2.2.1, hcert.2.2.2.1, hcert.2.2.2.2,
    hdom_part, hcorn_dual, hdom_obj, hcorn_obj, hno_y,
    fun φ ψ hq hpsi => by rw [← hdom_obj]; exact qa_nonneg_psi_le_kkn_partition hq hpsi hdom_part⟩

end PNP.Kamiyama10ProtocolPartitionAtlas
