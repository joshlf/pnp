/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BurgisserIkenmeyerFundInvCore

/-!
# Bürgisser–Ikenmeyer (2013) Hook Designs: Computable Non-Vanishing Witnesses

Companion to `PNP.BurgisserIkenmeyerFundInvCore`, formalizing the positive side of the hook-design
analysis of **P. Bürgisser & C. Ikenmeyer**, *"Explicit lower bounds via geometric complexity theory"*,
*STOC 2013*, pp. 141–150, `doi:10.1145/2488608.2488627` (§4.4).

## Main Results

- `detList`, `evalHookList`, `dfsList`, and `runHookList`: a computable, zero-skipping
  backtracking evaluator of the hook obstruction polynomial `f_{H_κ}((B₀ ⊗ B₁ ⊗ B₂) · M_m)` over `ℤ`.
- `detList_eq_matOfCols_det` and `runHookList_eq_eval_obstructionPoly`: kernel-checked soundness of the
  evaluator against the algebraic `obstructionPoly` of `PNP.BurgisserIkenmeyerFundInvCore`.
- `runHookList_H1_eq_four` and `runHookList_H2_eq_56`: choice-free `decide` witnesses, giving
  `eval_obstructionPoly_H1_matMul2` (`4 ≤ R̲(M_2)`) and `eval_obstructionPoly_H2_matMul3`
  (`7 ≤ R̲(M_3)`) over every field of characteristic zero, in contrast with the `m ≡ 3 (mod 4)`
  parity vanishing proved in the core module.
-/

namespace PNP.BurgisserIkenmeyerHookWitnesses

open scoped BigOperators
open Matrix Equiv
open PNP.HK71BilinearTensorRankCore
open PNP.KoszulFlatteningTensorCore
open PNP.BurgisserIkenmeyerFundInvCore
/-- `k × k` integer matrix extracted column-major from `cols : List (List ℤ)`. -/
def matOfCols (k : Nat) (cols : List (List ℤ)) : Matrix (Fin k) (Fin k) ℤ :=
  fun r c => (cols.getD c.val []).getD r.val 0
/-- `n × k` matrix extracted row-major from `B : List (List ℤ)`. -/
def matOfIntRows {K : Type*} [IntCast K] (n k : Nat) (B : List (List ℤ)) : Matrix (Fin n) (Fin k) K :=
  fun r c => ((B.getD r.val []).getD c.val 0 : K)
/-- Computable row-0 Laplace expansion accumulator over integer column lists. -/
def detRowGo (colsAll : List (List ℤ)) (subDet : List (List ℤ) → ℤ) : Nat → List (List ℤ) → ℤ → ℤ
  | _, [], acc => acc
  | i, c :: cs, acc => match c.head? with
    | none => detRowGo colsAll subDet (i + 1) cs acc
    | some a => if a = 0 then detRowGo colsAll subDet (i + 1) cs acc else detRowGo colsAll subDet (i + 1) cs
        (acc + (if i % 2 = 0 then a else -a) * subDet ((colsAll.eraseIdx i).map List.tail))
/-- Computable determinant of a `k × k` matrix stored column-major in `cols : List (List ℤ)`. -/
def detList : Nat → List (List ℤ) → ℤ | 0, _ => 1 | k + 1, cols => detRowGo cols (detList k) 0 cols 0
/-- Computable evaluation of one assignment `I : List Nat` inside `hookDesign κ`. -/
def evalHookList (κ : Nat) (u v w : List (List ℤ)) (I : List Nat) : ℤ :=
  let get0 (xs : List (List ℤ)) (idx : Nat) := (xs.getD idx []).headD 0
  let getV (xs : List (List ℤ)) (idx : Nat) := xs.getD idx []
  let prod0 (xs : List (List ℤ)) (start : Nat) :=
    (List.range κ).foldl (fun acc j => acc * get0 xs (I.getD (start + j) 0)) 1
  let s1 := prod0 u 0
  let s2 := prod0 v κ
  let s3 := prod0 w (2 * κ)
  if s1 = 0 || s2 = 0 || s3 = 0 then 0
  else
    let cols1 := [getV u (I.getD (3 * κ) 0)] ++ ((List.range κ).map fun j => getV u (I.getD (2 * κ + j) 0)) ++
      ((List.range κ).map fun j => getV u (I.getD (κ + j) 0))
    let cols2 := [getV v (I.getD (3 * κ) 0)] ++ ((List.range κ).map fun j => getV v (I.getD (2 * κ + j) 0)) ++
      ((List.range κ).map fun j => getV v (I.getD j 0))
    let cols3 := [getV w (I.getD (3 * κ) 0)] ++ ((List.range κ).map fun j => getV w (I.getD (κ + j) 0)) ++
      ((List.range κ).map fun j => getV w (I.getD j 0))
    s1 * s2 * s3 * detList (2 * κ + 1) cols1 * detList (2 * κ + 1) cols2 * detList (2 * κ + 1) cols3
/-- Backtracking sum over rank-1 indices with zero-skipping and duplicate-column pruning. -/
def dfsList (κ : Nat) (u v w : List (List ℤ)) (by1 by2 by3 allR : List Nat) (u1 u2 u3 : List (List ℤ))
    (Irev : List Nat) (idx : Nat) : Nat → ℤ
    | 0 => evalHookList κ u v w Irev.reverse
    | rem + 1 =>
    let cands := if idx < κ then by1 else if idx < 2 * κ then by2 else if idx < 3 * κ then by3 else allR
    let need1 := κ ≤ idx; let need2 := idx < κ ∨ 2 * κ ≤ idx; let need3 := idx < 2 * κ ∨ 3 * κ ≤ idx
    cands.foldl (fun acc t =>
      let ut := u.getD t []; let vt := v.getD t []; let wt := w.getD t []
      if (need1 && u1.any (· == ut)) || (need2 && u2.any (· == vt)) || (need3 && u3.any (· == wt)) then acc
      else acc + dfsList κ u v w by1 by2 by3 allR (if need1 then ut :: u1 else u1)
        (if need2 then vt :: u2 else u2) (if need3 then wt :: u3 else u3) (t :: Irev) (idx + 1) rem) 0
/-- Exact computable value of `f_{H_κ}((B₀ ⊗ B₁ ⊗ B₂) · M_m)` over `ℤ`. -/
def runHookList (κ m : Nat) (B0 B1 B2 : List (List ℤ)) : ℤ :=
  let n := 2 * κ + 1
  let B0r := (List.range m).flatMap fun i => (List.range m).map fun j =>
    (List.range n).map fun r => (B0.getD r []).getD (i * m + j) 0
  let B1r := (List.range m).flatMap fun j => (List.range m).map fun l =>
    (List.range n).map fun r => (B1.getD r []).getD (j * m + l) 0
  let B2r := (List.range m).flatMap fun i => (List.range m).map fun l =>
    (List.range n).map fun r => (B2.getD r []).getD (i * m + l) 0
  let allTriples := (List.range m).flatMap fun i => (List.range m).flatMap fun j => (List.range m).filterMap fun l =>
    let u := B0r.getD (i * m + j) []; let v := B1r.getD (j * m + l) []; let w := B2r.getD (i * m + l) []
    if u.any (· != 0) && v.any (· != 0) && w.any (· != 0) then some (u, v, w) else none
  let u := allTriples.map (·.1); let v := allTriples.map (·.2.1); let w := allTriples.map (·.2.2)
  let allR := List.range allTriples.length
  dfsList κ u v w (allR.filter fun t => (u.getD t []).headD 0 != 0)
    (allR.filter fun t => (v.getD t []).headD 0 != 0) (allR.filter fun t => (w.getD t []).headD 0 != 0)
    allR [] [] [] [] 0 (3 * κ + 1)
private lemma list_getD_tail (xs : List ℤ) (r : Nat) : xs.tail.getD r 0 = xs.getD (r + 1) 0 := by cases xs <;> simp
private lemma list_getD_eq_getElem {α : Type*} (l : List α) (i : Nat) (d : α) (h : i < l.length) :
    l.getD i d = l[i] := by simp [List.getD_eq_getElem?_getD, h]
private lemma matOfCols_minor (cols : List (List ℤ)) {k : Nat} (_hk : cols.length = k + 1) (c₀ : Fin (k + 1)) :
    matOfCols k ((cols.eraseIdx c₀.val).map List.tail) = (matOfCols (k + 1) cols).submatrix Fin.succ c₀.succAbove := by
  ext r c
  simp only [matOfCols, Matrix.submatrix_apply, Fin.val_succ, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_eraseIdx]
  by_cases hc : c.val < c₀.val
  · simp only [hc, ↓reduceIte, Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr hc), Fin.val_castSucc]
    cases cols[c.val]? <;> simp
  · simp only [hc, ↓reduceIte, Fin.succAbove_of_le_castSucc _ _ (Fin.not_lt.mp hc), Fin.val_succ]
    cases cols[c.val + 1]? <;> simp
private lemma if_mod_two_eq_negOnePow (i : Nat) (a : ℤ) : (if i % 2 = 0 then a else -a) = (-1 : ℤ) ^ i * a := by
  rcases Nat.even_or_odd i with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · simp [← two_mul, pow_mul]
  · simp [show (2 * q + 1) % 2 = 1 by omega, pow_add, pow_mul]
private lemma detRowGo_eq_sum (colsAll : List (List ℤ)) (subDet : List (List ℤ) → ℤ) {k : Nat}
    (_hlen : colsAll.length = k + 1) (hsub : ∀ j : Fin (k + 1), subDet ((colsAll.eraseIdx j.val).map List.tail) =
    ((matOfCols (k + 1) colsAll).submatrix Fin.succ j.succAbove).det) :
    ∀ (i : Nat) (rem : List (List ℤ)) (acc : ℤ), i + rem.length = k + 1 → (∀ d, rem[d]? = colsAll[i + d]?) →
    detRowGo colsAll subDet i rem acc = acc + ∑ j : Fin (k + 1),
    if i ≤ j.val then (-1 : ℤ) ^ j.val * matOfCols (k + 1) colsAll 0 j *
    ((matOfCols (k + 1) colsAll).submatrix Fin.succ j.succAbove).det else 0 := by
  intro i rem; induction rem generalizing i with
  | nil =>
      intro acc hsum _; simp only [List.length_nil, Nat.add_zero] at hsum; subst hsum
      simp [detRowGo, show ∀ j : Fin (k + 1), ¬ k + 1 ≤ j.val from fun j h => by omega]
  | cons c cs ih =>
      intro acc hsum hmem; have hi_lt : i < k + 1 := by simp only [List.length_cons] at hsum; omega
      have hci : colsAll[i]? = some c := by simpa using (hmem 0).symm
      have hih : ∀ acc', detRowGo colsAll subDet (i + 1) cs acc' = acc' + ∑ j : Fin (k + 1),
          if i + 1 ≤ j.val then (-1 : ℤ) ^ j.val * matOfCols (k + 1) colsAll 0 j *
            ((matOfCols (k + 1) colsAll).submatrix Fin.succ j.succAbove).det else 0 := fun acc' =>
        ih (i + 1) acc' (by simp only [List.length_cons] at hsum; omega) fun d => by
          rw [show (i + 1) + d = i + (d + 1) by omega]; exact hmem (d + 1)
      let f : Fin (k + 1) → ℤ := fun j => (-1 : ℤ) ^ j.val * matOfCols (k + 1) colsAll 0 j *
        ((matOfCols (k + 1) colsAll).submatrix Fin.succ j.succAbove).det
      have hsplit : (∑ j : Fin (k + 1), if i ≤ j.val then f j else 0) =
          f ⟨i, hi_lt⟩ + ∑ j : Fin (k + 1), if i + 1 ≤ j.val then f j else 0 := by
        let j0 : Fin (k + 1) := ⟨i, hi_lt⟩; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j0),
          ← Finset.add_sum_erase Finset.univ (fun j : Fin (k + 1) =>
            if i + 1 ≤ j.val then f j else 0) (Finset.mem_univ j0)]
        simp only [j0, le_rfl, ↓reduceIte, show ¬ i + 1 ≤ i by omega, zero_add]; congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne : j.val ≠ i := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
        by_cases hle : i ≤ j.val <;> simp [hle, show (i + 1 ≤ j.val ↔ i ≤ j.val) by omega]
      have hmat0 : matOfCols (k + 1) colsAll 0 ⟨i, hi_lt⟩ = c.headD 0 := by
        simp only [matOfCols, List.getD_eq_getElem?_getD, hci, Option.getD_some]; cases c <;> simp
      rcases c with _ | ⟨a, _⟩
      · simp only [detRowGo, List.head?_nil]; rw [hih, hsplit]
        have h0 : matOfCols (k + 1) colsAll 0 ⟨i, hi_lt⟩ = 0 := by simpa using hmat0
        simp [f, h0]
      · simp only [detRowGo, List.head?_cons]
        have ha : matOfCols (k + 1) colsAll 0 ⟨i, hi_lt⟩ = a := by simpa using hmat0
        by_cases ha0 : a = 0
        · simp only [ha0, ↓reduceIte]; rw [hih, hsplit]; simp only [f, ha, ha0, mul_zero, zero_mul, zero_add]
        · simp only [ha0, ↓reduceIte]; rw [hih, hsplit, hsub ⟨i, hi_lt⟩]
          dsimp only [f]; rw [ha, if_mod_two_eq_negOnePow]; ring
/-- Soundness of `detList`: for any `k`-column list `cols`, `detList k cols = (matOfCols k cols).det`. -/
theorem detList_eq_matOfCols_det : ∀ (k : Nat) (cols : List (List ℤ)), cols.length = k →
    detList k cols = (matOfCols k cols).det
  | 0, _, _ => by simp [detList]
  | k + 1, cols, hlen => by
      rw [detList, Matrix.det_succ_row_zero, detRowGo_eq_sum cols (detList k) hlen (fun j => by
        rw [detList_eq_matOfCols_det k _ (by rw [List.length_map, List.length_eraseIdx, hlen]; split_ifs <;> omega),
          matOfCols_minor cols hlen j]) 0 cols 0 (by omega) (fun _ => by simp)]
      simp
private def hookS1Pts (κ : Nat) : List (Fin (κ + 1) × Fin (κ + 1) × Fin (κ + 1)) :=
  [(0, 0, 0)] ++ ((List.finRange κ).map fun k => (0, 0, k.succ)) ++ ((List.finRange κ).map fun j => (0, j.succ, 0))
private def hookS2Pts (κ : Nat) : List (Fin (κ + 1) × Fin (κ + 1) × Fin (κ + 1)) :=
  [(0, 0, 0)] ++ ((List.finRange κ).map fun k => (0, 0, k.succ)) ++ ((List.finRange κ).map fun i => (i.succ, 0, 0))
private def hookS3Pts (κ : Nat) : List (Fin (κ + 1) × Fin (κ + 1) × Fin (κ + 1)) :=
  [(0, 0, 0)] ++ ((List.finRange κ).map fun j => (0, j.succ, 0)) ++ ((List.finRange κ).map fun i => (i.succ, 0, 0))
private lemma hook_tri_pairwise {κ : Nat} (f₁ f₂ : Fin κ → Fin (κ + 1) × Fin (κ + 1) × Fin (κ + 1))
    (hf₁ : ∀ a b : Fin κ, a.val < b.val → ptRank (f₁ a) < ptRank (f₁ b))
    (hf₂ : ∀ a b : Fin κ, a.val < b.val → ptRank (f₂ a) < ptRank (f₂ b))
    (h01 : ∀ y : Fin κ, 0 < ptRank (f₁ y)) (h02 : ∀ z : Fin κ, 0 < ptRank (f₂ z))
    (h12 : ∀ y z : Fin κ, ptRank (f₁ y) < ptRank (f₂ z)) :
    ([((0, 0, 0) : Fin (κ + 1) × Fin (κ + 1) × Fin (κ + 1))] ++ (List.finRange κ).map f₁ ++
    (List.finRange κ).map f₂).Pairwise (fun p q => ptRank p < ptRank q) := by
  have hp : ∀ (g : Fin κ → Fin (κ + 1) × Fin (κ + 1) × Fin (κ + 1)),
      (∀ a b : Fin κ, a.val < b.val → ptRank (g a) < ptRank (g b)) →
      ((List.finRange κ).map g).Pairwise (fun p q => ptRank p < ptRank q) := fun g hg =>
    List.pairwise_map.mpr (List.pairwise_iff_getElem.mpr fun _ _ _ _ h => by simp; exact hg _ _ h)
  rw [List.singleton_append, List.cons_append, List.pairwise_cons, List.pairwise_append]
  refine ⟨fun _ hy => ?_, hp f₁ hf₁, hp f₂ hf₂, fun _ hy _ hz => ?_⟩
  · rcases List.mem_append.mp hy with h | h <;> rcases List.mem_map.mp h with ⟨i, _, rfl⟩
    · simpa [ptRank] using h01 i
    · simpa [ptRank] using h02 i
  · rcases List.mem_map.mp hy with ⟨y, _, rfl⟩; rcases List.mem_map.mp hz with ⟨z, _, rfl⟩; exact h12 y z
private lemma finset_sort_eq_of_strict_ptRank {ℓ₁ ℓ₂ ℓ₃ : Nat} (e : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃))
    (L : List (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃)) (hmem : ∀ p, p ∈ L ↔ p ∈ e)
    (hpw : L.Pairwise (fun p q => ptRank p < ptRank q)) : e.sort ptLe = L :=
  List.Perm.eq_of_pairwise (fun a b _ _ => Std.Antisymm.antisymm a b) (e.pairwise_sort ptLe) (hpw.imp Nat.le_of_lt)
    ((List.perm_ext_iff_of_nodup (e.sort_nodup ptLe) (hpw.imp fun h heq => Nat.ne_of_lt h (congrArg ptRank heq))).mpr
      fun p => (e.mem_sort ptLe).trans (hmem p).symm)
private lemma sliceList_hookS1 (κ : Nat) : sliceList (slice1 (hookDesign κ) 0) = hookS1Pts κ :=
  finset_sort_eq_of_strict_ptRank _ _ (fun _ => by
    rw [slice1_hookDesign_zero]; simp [hookS1Pts]; tauto)
    (hook_tri_pairwise _ _ (fun _ _ h => by simp [ptRank]; omega) (fun _ _ h => by simp [ptRank]; exact h)
      (fun _ => by simp [ptRank]) (fun _ => by simp [ptRank])
      (fun k j => by simp [ptRank]; nlinarith [Nat.le_mul_of_pos_left (κ + 1) (Nat.succ_pos j.val), k.isLt]))
private lemma sliceList_hookS2 (κ : Nat) : sliceList (slice2 (hookDesign κ) 0) = hookS2Pts κ :=
  finset_sort_eq_of_strict_ptRank _ _ (fun _ => by
    rw [slice2_hookDesign_zero]; simp [hookS2Pts]; tauto)
    (hook_tri_pairwise _ _ (fun _ _ h => by simp [ptRank]; omega) (fun _ _ h => by simp [ptRank]; exact h)
      (fun _ => by simp [ptRank]) (fun _ => by simp [ptRank]) (fun k i => by
        simp [ptRank]; have h1 := Nat.le_mul_of_pos_left (κ + 1) (Nat.succ_pos i.val); nlinarith [h1, k.isLt]))
private lemma sliceList_hookS3 (κ : Nat) : sliceList (slice3 (hookDesign κ) 0) = hookS3Pts κ :=
  finset_sort_eq_of_strict_ptRank _ _ (fun _ => by
    rw [slice3_hookDesign_zero]; simp [hookS3Pts]; tauto)
    (hook_tri_pairwise _ _ (fun _ _ h => by simp [ptRank]; exact h) (fun _ _ h => by simp [ptRank]; exact h)
      (fun _ => by simp [ptRank]) (fun _ => by simp [ptRank]) (fun j _ => by simp [ptRank]; nlinarith [j.isLt]))
private def natOfHookPt (κ : Nat) (p : Fin (κ + 1) × Fin (κ + 1) × Fin (κ + 1)) : Nat :=
  if p.1.val ≠ 0 then p.1.val - 1 else if p.2.1.val ≠ 0 then κ + (p.2.1.val - 1)
  else if p.2.2.val ≠ 0 then 2 * κ + (p.2.2.val - 1) else 3 * κ
private lemma natOfHookPt_lt {κ : Nat} {p : Fin (κ + 1) × Fin (κ + 1) × Fin (κ + 1)} : natOfHookPt κ p < 3 * κ + 1 := by
  dsimp [natOfHookPt]; split_ifs <;> omega
private def hookPtOfNat (κ : Nat) (idx : Nat) : Fin (κ + 1) × Fin (κ + 1) × Fin (κ + 1) :=
  if h1 : idx < κ then (⟨idx + 1, by omega⟩, 0, 0) else if h2 : idx < 2 * κ then (0, ⟨idx - κ + 1, by omega⟩, 0)
  else if h3 : idx < 3 * κ then (0, 0, ⟨idx - 2 * κ + 1, by omega⟩) else (0, 0, 0)
private lemma hookPtOfNat_mem {κ p : Nat} : hookPtOfNat κ p ∈ hookDesign κ := by
  dsimp [hookPtOfNat]; split_ifs <;> simp [mem_hookDesign_iff]
private def hookPtEquiv (κ : Nat) : Fin (3 * κ + 1) ≃ ↥(hookDesign κ) where
  toFun i := ⟨hookPtOfNat κ i.val, hookPtOfNat_mem⟩
  invFun p := ⟨natOfHookPt κ p.1, natOfHookPt_lt⟩
  left_inv i := Fin.ext (by dsimp [hookPtOfNat, natOfHookPt]; split_ifs <;> simp_all <;> omega)
  right_inv p := Subtype.ext (by
    rcases p with ⟨⟨a, b, c⟩, hp⟩; dsimp [hookPtOfNat, natOfHookPt]
    have h31 : ¬ 3 * κ < κ := by omega
    have h32 : ¬ 3 * κ < 2 * κ := by omega
    rcases (mem_hookDesign_iff _).mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · by_cases hc : c.val = 0
      · simp [hc, h31, h32]; exact Fin.ext hc.symm
      · have := c.isLt; simp [hc, show ¬ 2 * κ + (c.val - 1) < κ by omega,
          show ¬ 2 * κ + (c.val - 1) < 2 * κ by omega, show 2 * κ + (c.val - 1) < 3 * κ by omega]
        exact Fin.ext (by simp; omega)
    · by_cases hb : b.val = 0
      · simp [hb, h31, h32]; exact Fin.ext hb.symm
      · have := b.isLt; simp [hb, show ¬ κ + (b.val - 1) < κ by omega, show κ + (b.val - 1) < 2 * κ by omega]
        exact Fin.ext (by simp; omega)
    · by_cases ha : a.val = 0
      · simp [ha, h31, h32]; exact Fin.ext ha.symm
      · have := a.isLt; simp [ha, show a.val - 1 < κ by omega]; exact Fin.ext (by simp; omega))
private lemma hookPtOfNat_nat {κ p : Nat} (hp : p < 3 * κ + 1) : natOfHookPt κ (hookPtOfNat κ p) = p :=
  congrArg Fin.val ((hookPtEquiv κ).left_inv ⟨p, hp⟩)
private lemma foldl_mul_eq_prod {α : Type*} (f : α → ℤ) (xs : List α) (a : ℤ) :
    xs.foldl (fun acc x => acc * f x) a = a * (xs.map f).prod := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih]; ring
private lemma prod_list_range_eq_fin (f : Nat → ℤ) : ∀ n : Nat, ((List.range n).map f).prod = ∏ j : Fin n, f j.val
  | 0 => by simp
  | n + 1 => by
      rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
        Fin.prod_univ_castSucc, prod_list_range_eq_fin f n]; rfl
private lemma foldl_add_eq_sum {α : Type*} (f : α → ℤ) (xs : List α) (a : ℤ) :
    xs.foldl (fun acc x => acc + f x) a = a + (xs.map f).sum := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; ring
private lemma sum_sublist_range {N : Nat} (xs : List Nat) (hnd : xs.Nodup) (hmem : ∀ t ∈ xs, t < N) (f : Nat → ℤ)
    (hzero : ∀ t < N, t ∉ xs → f t = 0) : (xs.map f).sum = ∑ t : Fin N, f t.val := by
  have heq : ∀ k, (∑ t : Fin k, f t.val) = ((List.range k).map f).sum := fun k => by
    induction k with | zero => simp | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        Fin.sum_univ_castSucc]; simp [ih]
  have hfilt : List.Perm xs ((List.range N).filter (fun t => decide (t ∈ xs))) :=
    (List.perm_ext_iff_of_nodup hnd ((List.nodup_range).filter _)).mpr fun t => by
      simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]; exact ⟨fun ht => ⟨hmem t ht, ht⟩, fun h => h.2⟩
  rw [heq N, (hfilt.map f).sum_eq]
  have hsum : ∀ (l : List Nat), (∀ t ∈ l, t ∉ xs → f t = 0) →
      ((l.filter (fun t => decide (t ∈ xs))).map f).sum = (l.map f).sum := fun l hl => by
    induction l with | nil => rfl | cons a as ih =>
      by_cases ha : a ∈ xs
      · simp [ha, ih fun t ht => hl t (List.mem_cons_of_mem _ ht)]
      · simp [ha, hl a List.mem_cons_self ha, ih fun t ht => hl t (List.mem_cons_of_mem _ ht)]
  exact hsum (List.range N) fun t ht => hzero t (List.mem_range.mp ht)
private lemma list_getElemZero_getD (xs : List ℤ) : xs[0]?.getD 0 = xs.head?.getD 0 := by cases xs <;> rfl
private lemma hookS1Pts_len (κ : Nat) : (hookS1Pts κ).length = 2 * κ + 1 := by simp [hookS1Pts]; omega
private lemma hookS2Pts_len (κ : Nat) : (hookS2Pts κ).length = 2 * κ + 1 := by simp [hookS2Pts]; omega
private lemma hookS3Pts_len (κ : Nat) : (hookS3Pts κ).length = 2 * κ + 1 := by simp [hookS3Pts]; omega
private lemma getD_hook_tri {α : Type*} (x₀ d₀ : α) (L₁ L₂ : List α) {k c : Nat}
    (h1 : L₁.length = k) (hc : c < 2 * k + 1) : ([x₀] ++ L₁ ++ L₂).getD c d₀ =
    if c = 0 then x₀ else if c < k + 1 then L₁.getD (c - 1) d₀ else L₂.getD (c - (k + 1)) d₀ := by
  rcases c with _ | c
  · simp
  · rw [List.singleton_append, List.cons_append, List.getD_cons_succ, List.getD_eq_getElem?_getD]
    by_cases hlt : c < k
    · simp [show c + 1 < k + 1 by omega, List.getElem?_append_left (by omega : c < L₁.length),
        List.getD_eq_getElem?_getD]
    · simp [show ¬ c + 1 < k + 1 by omega,
        List.getElem?_append_right (by omega : L₁.length ≤ c), h1, List.getD_eq_getElem?_getD]
private lemma getD_map_range {α : Type*} (κ i : Nat) (d : α) (g : Nat → α) (hi : i < κ) :
    ((List.range κ).map g).getD i d = g i := by
  rw [list_getD_eq_getElem (d := d) _ _ (by simp [hi]), List.getElem_map, List.getElem_range]
private lemma hookPts_natIdx_tri {κ c : Nat} (pts : List (Fin (κ + 1) × Fin (κ + 1) × Fin (κ + 1)))
    (hlen : pts.length = 2 * κ + 1) (hc : c < 2 * κ + 1) (f₁ f₂ : Fin κ → Fin (κ + 1) × Fin (κ + 1) × Fin (κ + 1))
    (hpts : pts = [(0, 0, 0)] ++ (List.finRange κ).map f₁ ++ (List.finRange κ).map f₂) :
    natOfHookPt κ (pts[c]'(by rw [hlen]; exact hc)) = if h0 : c = 0 then 3 * κ
    else if hlt : c < κ + 1 then natOfHookPt κ (f₁ ⟨c - 1, by omega⟩)
    else natOfHookPt κ (f₂ ⟨c - (κ + 1), by omega⟩) := by
  rw [← list_getD_eq_getElem _ _ (0, 0, 0) (by rw [hlen]; exact hc), hpts, getD_hook_tri _ _ _ _ (by simp) hc]
  split_ifs with h0 hlt
  · simp [natOfHookPt]
  · rw [list_getD_eq_getElem (d := (0, 0, 0)) _ _ (by simp; omega), List.getElem_map, List.getElem_finRange]; rfl
  · rw [list_getD_eq_getElem (d := (0, 0, 0)) _ _ (by simp; omega), List.getElem_map, List.getElem_finRange]; rfl
private lemma detList_hookSlice_eq {κ : Nat} {e : Finset (Fin (κ + 1) × Fin (κ + 1) × Fin (κ + 1))}
    (hc : e.card = 2 * κ + 1) (hle : e.card ≤ 2 * κ + 1) (heH : ∀ p ∈ e, p ∈ hookDesign κ)
    (pts : List (Fin (κ + 1) × Fin (κ + 1) × Fin (κ + 1))) (hpts_len : pts.length = 2 * κ + 1)
    (hsl : sliceList e = pts) (xs : List (List ℤ)) (IL : List Nat) (cols : List (List ℤ))
    (hlen : cols.length = 2 * κ + 1) (hcol : ∀ c : Fin (2 * κ + 1), cols.getD c.val [] =
    xs.getD (IL.getD (natOfHookPt κ (pts[c.val]'(by rw [hpts_len]; exact c.isLt))) 0) []) :
    detList (2 * κ + 1) cols = sliceDet e hle
    (extendZero (hookDesign κ) fun p r => (xs.getD (IL.getD (natOfHookPt κ p.1) 0) []).getD r.val 0) := by
  rw [detList_eq_matOfCols_det _ _ hlen]; let e₀ := finCongr hc
  rw [sliceDet, ← Matrix.det_reindex_self e₀]; congr 1; ext r c; have hm := heH _ (sliceElem_mem e (e₀.symm c))
  have hpt : sliceElem e (e₀.symm c) = pts[c.val]'(by rw [hpts_len]; exact c.isLt) := by
    simp only [sliceElem, sliceEquiv, Equiv.ofBijective_apply, hsl]; rfl
  rw [hpt] at hm; dsimp only [matOfCols, Matrix.reindex_apply, Matrix.submatrix_apply, sliceMatrix, extendZero]
  rw [hpt]; simp only [hm, ↓reduceDIte, hcol c]; rfl
private lemma evalHookList_eq_evalDesign (κ : Nat) (u v w : List (List ℤ)) (IL : List Nat) :
    let colV (xs : List (List ℤ)) (idx : Nat) : Fin (2 * κ + 1) → ℤ := fun r => (xs.getD idx []).getD r.val 0
    evalHookList κ u v w IL = evalDesign (hookDesign κ) (hookDesign_sliceCardLe κ)
      (extendZero (hookDesign κ) fun p => colV u (IL.getD (natOfHookPt κ p.1) 0))
      (extendZero (hookDesign κ) fun p => colV v (IL.getD (natOfHookPt κ p.1) 0))
      (extendZero (hookDesign κ) fun p => colV w (IL.getD (natOfHookPt κ p.1) 0)) := by
  intro colV; let hS := hookDesign_sliceCardLe κ
  have hs_sl : ∀ (sl : Fin (κ + 1) → Finset _) (hsl : ∀ j : Fin (κ + 1), (sl j).card ≤ 2 * κ + 1)
      (xs : List (List ℤ)) (st : Nat) (pt : Fin κ → Fin (κ + 1) × Fin (κ + 1) × Fin (κ + 1)),
      (∀ j : Fin κ, sl j.succ = {pt j}) → (∀ j : Fin κ, pt j ∈ hookDesign κ) →
      (∀ j : Fin κ, natOfHookPt κ (pt j) = st + j.val) → (∏ i : Fin (κ + 1), sliceDet (sl i) (hsl i)
          (extendZero (hookDesign κ) fun p => colV xs (IL.getD (natOfHookPt κ p.1) 0))) =
        (∏ j : Fin κ, (xs.getD (IL.getD (st + j.val) 0) []).headD 0) * sliceDet (sl 0) (hsl 0)
          (extendZero (hookDesign κ) fun p => colV xs (IL.getD (natOfHookPt κ p.1) 0)) := fun sl hsl xs st pt hs hm
            hn => by
    rw [Fin.prod_univ_succ, mul_comm]; refine congrArg (· * _) (Finset.prod_congr rfl fun j _ => ?_)
    rw [sliceDet_singleton (hsl j.succ) (Nat.succ_pos _) (pt j) (hs j)]
    simp [extendZero, hm j, colV, hn j, list_getElemZero_getD]
  have hs1 := by
    simpa only [zero_add] using hs_sl (slice1 (hookDesign κ)) hS.1 u 0 (fun j => (j.succ, 0, 0))
      (fun j => slice1_hookDesign_ne_zero (Fin.succ_ne_zero j))
      (fun _ => (mem_hookDesign_iff _).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))) (fun _ => by simp [natOfHookPt])
  have hs2 := hs_sl (slice2 (hookDesign κ)) hS.2.1 v κ (fun j => (0, j.succ, 0))
    (fun j => slice2_hookDesign_ne_zero (Fin.succ_ne_zero j))
    (fun _ => (mem_hookDesign_iff _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))) (fun _ => by simp [natOfHookPt])
  have hs3 := hs_sl (slice3 (hookDesign κ)) hS.2.2 w (2 * κ) (fun l => (0, 0, l.succ))
    (fun l => slice3_hookDesign_ne_zero (Fin.succ_ne_zero l))
    (fun _ => (mem_hookDesign_iff _).mpr (Or.inl ⟨rfl, rfl⟩)) (fun _ => by simp [natOfHookPt])
  have hfold_fin : ∀ (xs : List (List ℤ)) (st : Nat),
      ((List.range κ).foldl (fun acc j => acc * (xs.getD (IL.getD (st + j) 0) []).headD 0) 1) =
        ∏ j : Fin κ, (xs.getD (IL.getD (st + j.val) 0) []).headD 0 := fun _ _ => by
    rw [foldl_mul_eq_prod, one_mul, prod_list_range_eq_fin]
  have hs1' := by simpa only [zero_add] using hfold_fin u 0
  have hs2' := hfold_fin v κ; have hs3' := hfold_fin w (2 * κ)
  have hget_tri : ∀ (x₀ : List ℤ) (f₁ f₂ : Nat → List ℤ) (c : Nat), c < 2 * κ + 1 →
      (([x₀] ++ ((List.range κ).map f₁) ++ ((List.range κ).map f₂)).getD c []) =
        if c = 0 then x₀ else if c < κ + 1 then f₁ (c - 1) else f₂ (c - (κ + 1)) := fun x₀ f₁ f₂ c hc => by
    rw [getD_hook_tri _ _ _ _ (by simp) hc]; split_ifs
    · rfl
    · rw [getD_map_range _ _ _ _ (by omega)]
    · rw [getD_map_range _ _ _ _ (by omega)]
  let mkTriCols (xs : List (List ℤ)) (s1 s2 : Nat) := [xs.getD (IL.getD (3 * κ) 0) []] ++
    ((List.range κ).map fun j => xs.getD (IL.getD (s1 + j) 0) []) ++
    ((List.range κ).map fun j => xs.getD (IL.getD (s2 + j) 0) [])
  have hdet_tri : ∀ (sl : Finset _) (hc : sl.card = 2 * κ + 1) (hle : sl.card ≤ 2 * κ + 1) (heH : ∀ x ∈ sl, x ∈
    hookDesign κ)
      (xs : List (List ℤ)) (s1 s2 : Nat) (f₁ f₂ : Fin κ → Fin (κ + 1) × Fin (κ + 1) × Fin (κ + 1))
      (hsl : sliceList sl = [(0, 0, 0)] ++ (List.finRange κ).map f₁ ++ (List.finRange κ).map f₂)
      (hf₁ : ∀ j : Fin κ, natOfHookPt κ (f₁ j) = s1 + j.val) (hf₂ : ∀ j : Fin κ, natOfHookPt κ (f₂ j) = s2 + j.val),
      detList (2 * κ + 1) (mkTriCols xs s1 s2) =
        sliceDet sl hle (extendZero (hookDesign κ) fun p => colV xs (IL.getD (natOfHookPt κ p.1) 0)) :=
    fun sl hc hle heH xs s1 s2 f₁ f₂ hsl hf₁ hf₂ =>
      detList_hookSlice_eq hc hle heH _ (by simp; omega) hsl xs IL _ (by simp [mkTriCols]; omega) fun c => by
        rw [hget_tri _ _ _ c.val c.isLt, hookPts_natIdx_tri _ (by simp; omega) c.isLt _ _ rfl]
        split_ifs <;> simp only [hf₁, hf₂]
  have hdet1 := hdet_tri _ (slice1_hookDesign_zero_card κ) (hS.1 0) (fun _ hx => (Finset.mem_filter.mp hx).1)
    u (2 * κ) κ _ _ (sliceList_hookS1 κ) (fun _ => by simp [natOfHookPt]) (fun _ => by simp [natOfHookPt])
  have hdet2 := hdet_tri _ (slice2_hookDesign_zero_card κ) (hS.2.1 0) (fun _ hx => (Finset.mem_filter.mp hx).1)
    v (2 * κ) 0 _ _ (sliceList_hookS2 κ) (fun _ => by simp [natOfHookPt]) (fun _ => by simp [natOfHookPt])
  have hdet3 := hdet_tri _ (slice3_hookDesign_zero_card κ) (hS.2.2 0) (fun _ hx => (Finset.mem_filter.mp hx).1)
    w κ 0 _ _ (sliceList_hookS3 κ) (fun _ => by simp [natOfHookPt]) (fun _ => by simp [natOfHookPt])
  dsimp only [evalHookList]; simp only [zero_add]; split_ifs with h0
  · simp only [Bool.or_eq_true, decide_eq_true_eq] at h0; rcases h0 with (h | h) | h
    · rw [evalDesign, mul_assoc, hs1, ← hs1', h]; ring
    · rw [evalDesign, mul_assoc, hs2, ← hs2', h]; ring
    · rw [evalDesign, mul_assoc, hs3, ← hs3', h]; ring
  · rw [evalDesign, mul_assoc, hs1, hs2, hs3, hs1', hs2', hs3', ← hdet1, ← hdet2, ← hdet3]
    simp only [mkTriCols, zero_add]; ring
private lemma hookPtOfNat_ne_of_lt {κ p q : Nat} (hpq : p < q) (hq3 : q < 3 * κ + 1) :
    hookPtOfNat κ p ≠ hookPtOfNat κ q := fun h => Nat.ne_of_lt hpq
  (by have := congrArg (natOfHookPt κ) h; rwa [hookPtOfNat_nat (by omega), hookPtOfNat_nat hq3] at this)
private lemma hook_dup_J_eq {κ p q : Nat} (xs : List (List ℤ)) (IL : List Nat) (hq3 : q < 3 * κ + 1) (hpq : p < q)
    (heq : xs.getD (IL.getD p 0) [] = xs.getD (IL.getD q 0) []) :
    (extendZero (hookDesign κ) fun a (s : Fin (2 * κ + 1)) =>
    (xs.getD (IL.getD (natOfHookPt κ a.1) 0) []).getD s.val 0) (hookPtOfNat κ p) =
    (extendZero (hookDesign κ) fun a (s : Fin (2 * κ + 1)) =>
    (xs.getD (IL.getD (natOfHookPt κ a.1) 0) []).getD s.val 0) (hookPtOfNat κ q) := funext fun _ => by
  simp only [extendZero, hookPtOfNat_mem, ↓reduceDIte]; rw [hookPtOfNat_nat (by omega), hookPtOfNat_nat hq3, heq]
private lemma evalHookList_eq_zero_of_slice1_dup {κ p q : Nat} (u v w : List (List ℤ)) (IL : List Nat) (hp : κ ≤ p)
    (hq : κ ≤ q) (hpq : p < q) (hq3 : q < 3 * κ + 1) (heq : u.getD (IL.getD p 0) [] = u.getD (IL.getD q 0) []) :
    evalHookList κ u v w IL = 0 := by
  rw [evalHookList_eq_evalDesign]; have hm : ∀ k, κ ≤ k → hookPtOfNat κ k ∈ slice1 (hookDesign κ) 0 := fun k hk =>
    Finset.mem_filter.mpr ⟨hookPtOfNat_mem, by dsimp [hookPtOfNat]; split_ifs <;> first | rfl | omega⟩
  exact mul_eq_zero_of_left (mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ 0) (sliceDet_eq_zero_of_eq
    ((hookDesign_sliceCardLe κ).1 0) (hm p hp) (hm q hq) (hookPtOfNat_ne_of_lt hpq hq3)
    (hook_dup_J_eq u IL hq3 hpq heq))) _) _
private lemma evalHookList_eq_zero_of_slice2_dup {κ p q : Nat} (u v w : List (List ℤ)) (IL : List Nat)
    (hp : p < κ ∨ 2 * κ ≤ p) (hq : q < κ ∨ 2 * κ ≤ q) (hpq : p < q) (hq3 : q < 3 * κ + 1)
    (heq : v.getD (IL.getD p 0) [] = v.getD (IL.getD q 0) []) : evalHookList κ u v w IL = 0 := by
  rw [evalHookList_eq_evalDesign]; have hm : ∀ k, k < κ ∨ 2 * κ ≤ k → hookPtOfNat κ k ∈ slice2 (hookDesign κ) 0 :=
    fun k hk => Finset.mem_filter.mpr ⟨hookPtOfNat_mem, by
      dsimp [hookPtOfNat]; rcases hk with h | h <;> split_ifs <;> first | rfl | omega⟩
  exact mul_eq_zero_of_left (mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ 0) (sliceDet_eq_zero_of_eq
    ((hookDesign_sliceCardLe κ).2.1 0) (hm p hp) (hm q hq) (hookPtOfNat_ne_of_lt hpq hq3)
    (hook_dup_J_eq v IL hq3 hpq heq)))) _
private lemma evalHookList_eq_zero_of_slice3_dup {κ p q : Nat} (u v w : List (List ℤ)) (IL : List Nat)
    (hp : p < 2 * κ ∨ 3 * κ ≤ p) (hq : q < 2 * κ ∨ 3 * κ ≤ q) (hpq : p < q) (hq3 : q < 3 * κ + 1)
    (heq : w.getD (IL.getD p 0) [] = w.getD (IL.getD q 0) []) : evalHookList κ u v w IL = 0 := by
  rw [evalHookList_eq_evalDesign]; have hm : ∀ k, k < 2 * κ ∨ 3 * κ ≤ k → hookPtOfNat κ k ∈ slice3 (hookDesign κ) 0 :=
    fun k hk => Finset.mem_filter.mpr ⟨hookPtOfNat_mem, by
      dsimp [hookPtOfNat]; rcases hk with h | h <;> split_ifs <;> first | rfl | omega⟩
  exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ 0) (sliceDet_eq_zero_of_eq
    ((hookDesign_sliceCardLe κ).2.2 0) (hm p hp) (hm q hq) (hookPtOfNat_ne_of_lt hpq hq3)
    (hook_dup_J_eq w IL hq3 hpq heq)))
private lemma evalHookList_eq_zero_of_head_zero {κ idx : Nat} (u v w : List (List ℤ)) (IL : List Nat) :
    (idx < κ → (u.getD (IL.getD idx 0) []).headD 0 = 0 → evalHookList κ u v w IL = 0) ∧
    (κ ≤ idx → idx < 2 * κ → (v.getD (IL.getD idx 0) []).headD 0 = 0 → evalHookList κ u v w IL = 0) ∧
    (2 * κ ≤ idx → idx < 3 * κ → (w.getD (IL.getD idx 0) []).headD 0 = 0 → evalHookList κ u v w IL = 0) := by
  have hz : ∀ (xs : List (List ℤ)) (st : Nat), st ≤ idx → idx < st + κ → (xs.getD (IL.getD idx 0) []).headD 0 = 0 →
      ((List.range κ).foldl (fun acc j => acc * (xs.getD (IL.getD (st + j) 0) []).headD 0) 1) = 0 := fun xs st h1 h2
        h => by
    rw [foldl_mul_eq_prod, one_mul, prod_list_range_eq_fin]
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨idx - st, by omega⟩) (by simpa [Nat.add_sub_cancel' h1] using h)
  refine ⟨fun h1 h => ?_, fun h1 h2 h => ?_, fun h1 h2 h => ?_⟩ <;> dsimp only [evalHookList]
  · simp only [hz u 0 (Nat.zero_le _) (by omega) h, decide_true, Bool.true_or, ↓reduceIte]
  · simp only [hz v κ h1 (by omega) h, decide_true, Bool.or_true, Bool.true_or, ↓reduceIte]
  · simp only [hz w (2 * κ) h1 (by omega) h, decide_true, Bool.or_true, ↓reduceIte]
private lemma foldl_add_ite_zero {α : Type*} (p : α → Bool) (f : α → ℤ) (xs : List α) (a : ℤ) :
    xs.foldl (fun acc x => if p x then acc else acc + f x) a = a + (xs.map fun x => if p x then (0 : ℤ) else f x).sum
      := by
  have h : (fun acc x => if p x then acc else acc + f x) = (fun acc x => acc + if p x then (0 : ℤ) else f x) :=
    by funext _ _; split_ifs <;> simp
  rw [h, foldl_add_eq_sum]
private lemma hook_hist_step (P : Nat → Prop) (idx : Nat) [Decidable (P idx)] (val : List ℤ) (xs : List (List ℤ))
    (seq0 seq1 : Nat → List ℤ) (hseq : ∀ p < idx + 1, seq1 p = if p < idx then seq0 p else val)
    (hxs : ∀ x, x ∈ xs ↔ ∃ p, P p ∧ p < idx ∧ seq0 p = x) :
    ∀ x, x ∈ (if P idx then val :: xs else xs) ↔ ∃ p, P p ∧ p < idx + 1 ∧ seq1 p = x := by
  intro x; by_cases hn : P idx <;> simp only [hn, ↓reduceIte, List.mem_cons, hxs] <;> constructor
  · rintro (rfl | ⟨p, hp1, hp2, hpx⟩)
    · exact ⟨idx, hn, Nat.lt_succ_self idx, by simp [hseq idx (Nat.lt_succ_self idx)]⟩
    · exact ⟨p, hp1, Nat.lt_succ_of_lt hp2, by simp [hseq p (Nat.lt_succ_of_lt hp2), hp2, hpx]⟩
  · rintro ⟨p, hp1, hp2, hpx⟩; by_cases hlt : p < idx
    · right; exact ⟨p, hp1, hlt, by simpa [hseq p hp2, hlt] using hpx⟩
    · left; rw [show p = idx by omega] at hpx; simpa [hseq idx (Nat.lt_succ_self idx)] using hpx.symm
  · rintro ⟨p, hp1, hp2, hpx⟩; exact ⟨p, hp1, Nat.lt_succ_of_lt hp2, by simp [hseq p (Nat.lt_succ_of_lt hp2), hp2, hpx]⟩
  · rintro ⟨p, hp1, hp2, hpx⟩
    have hlt : p < idx := lt_of_le_of_ne (Nat.lt_succ_iff.mp hp2) fun h => hn (h ▸ hp1)
    exact ⟨p, hp1, hlt, by simpa [hseq p hp2, hlt] using hpx⟩
private lemma dfsList_eq_sum (κ N : Nat) (u v w : List (List ℤ)) : let allR := List.range N
    let by1 := allR.filter fun t => (u.getD t []).headD 0 != 0
    let by2 := allR.filter fun t => (v.getD t []).headD 0 != 0
    let by3 := allR.filter fun t => (w.getD t []).headD 0 != 0
    ∀ (rem idx : Nat) (Irev : List Nat) (u1 u2 u3 : List (List ℤ)), idx + rem = 3 * κ + 1 → Irev.length = idx →
      (∀ x, x ∈ u1 ↔ ∃ p, κ ≤ p ∧ p < idx ∧ u.getD (Irev.reverse.getD p 0) [] = x) →
      (∀ x, x ∈ u2 ↔ ∃ p, (p < κ ∨ 2 * κ ≤ p) ∧ p < idx ∧ v.getD (Irev.reverse.getD p 0) [] = x) →
      (∀ x, x ∈ u3 ↔ ∃ p, (p < 2 * κ ∨ 3 * κ ≤ p) ∧ p < idx ∧ w.getD (Irev.reverse.getD p 0) [] = x) →
      dfsList κ u v w by1 by2 by3 allR u1 u2 u3 Irev idx rem =
        ∑ g : Fin rem → Fin N, evalHookList κ u v w (Irev.reverse ++ List.ofFn fun p => (g p).val) := by
  intro allR by1 by2 by3 rem; induction rem with
  | zero => intro idx Irev _ _ _ _ _ _ _ _; simp [dfsList]
  | succ rem ih =>
      intro idx Irev u1 u2 u3 hsum hlen hu1 hu2 hu3; dsimp only [dfsList]; rw [foldl_add_ite_zero, zero_add]
      let cands := if idx < κ then by1 else if idx < 2 * κ then by2 else if idx < 3 * κ then by3 else allR
      let fullTerm : Nat → ℤ := fun t => ∑ g : Fin rem → Fin N,
        evalHookList κ u v w (Irev.reverse ++ t :: List.ofFn fun p => (g p).val)
      have hcands_nd : cands.Nodup := by dsimp [cands]; split_ifs <;> simp [by1, by2, by3, allR, List.Nodup.filter,
        List.nodup_range]
      have hcands_lt : ∀ t ∈ cands, t < N := fun t ht => by dsimp [cands] at ht; split_ifs at ht <;> simp_all [by1,
        by2, by3, allR]
      have hzero_out : ∀ t < N, t ∉ cands → fullTerm t = 0 := fun t htN ht => Finset.sum_eq_zero fun g _ => by
        let IL := Irev.reverse ++ t :: List.ofFn fun p => (g p).val
        have hIL_idx : IL.getD idx 0 = t := by simp [IL, List.getD_eq_getElem?_getD, hlen]
        dsimp [cands] at ht; split_ifs at ht with h1 h2 h3
        · simp only [by1, allR, List.mem_filter, List.mem_range, bne_iff_ne, ne_eq, not_and, not_not] at ht
          exact (evalHookList_eq_zero_of_head_zero u v w IL).1 h1 (by rw [hIL_idx]; exact ht htN)
        · simp only [by2, allR, List.mem_filter, List.mem_range, bne_iff_ne, ne_eq, not_and, not_not] at ht
          exact (evalHookList_eq_zero_of_head_zero u v w IL).2.1 (by omega) h2 (by rw [hIL_idx]; exact ht htN)
        · simp only [by3, allR, List.mem_filter, List.mem_range, bne_iff_ne, ne_eq, not_and, not_not] at ht
          exact (evalHookList_eq_zero_of_head_zero u v w IL).2.2 (by omega) h3 (by rw [hIL_idx]; exact ht htN)
        · exact absurd (List.mem_range.mpr htN) ht
      have hbody : ∀ t,
        (if (κ ≤ idx && u1.any (· == u.getD t [])) || ((idx < κ ∨ 2 * κ ≤ idx) && u2.any (· == v.getD t [])) ||
            ((idx < 2 * κ ∨ 3 * κ ≤ idx) && u3.any (· == w.getD t [])) then (0 : ℤ) else dfsList κ u v w by1 by2 by3
              allR
            (if κ ≤ idx then u.getD t [] :: u1 else u1) (if idx < κ ∨ 2 * κ ≤ idx then v.getD t [] :: u2 else u2)
            (if idx < 2 * κ ∨ 3 * κ ≤ idx then w.getD t [] :: u3 else u3) (t :: Irev) (idx + 1) rem) = fullTerm t :=
              fun t => by
        by_cases hpr : ((κ ≤ idx && u1.any (· == u.getD t [])) || ((idx < κ ∨ 2 * κ ≤ idx) && u2.any (· == v.getD t
          [])) ||
            ((idx < 2 * κ ∨ 3 * κ ≤ idx) && u3.any (· == w.getD t []))) = true
        · simp only [hpr, ↓reduceIte]; symm; refine Finset.sum_eq_zero fun g _ => ?_
          let IL := Irev.reverse ++ t :: List.ofFn fun p => (g p).val
          have hIL_idx : IL.getD idx 0 = t := by simp [IL, List.getD_eq_getElem?_getD, hlen]
          have hIL_lt : ∀ p < idx, IL.getD p 0 = Irev.reverse.getD p 0 := fun p hp => by
            simp [IL, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hlen,
              hp] : p < Irev.reverse.length)]
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at hpr
          rcases hpr with (⟨hnd1, x, hxu, rfl⟩ | ⟨hnd2, x, hxv, rfl⟩) | ⟨hnd3, x, hxw, rfl⟩
          · obtain ⟨p, hp1, hp2, hpx⟩ := (hu1 _).mp hxu
            exact evalHookList_eq_zero_of_slice1_dup u v w IL hp1 hnd1 hp2 (by omega) (by rw [hIL_lt p hp2, hIL_idx,
              hpx])
          · obtain ⟨p, hp1, hp2, hpx⟩ := (hu2 _).mp hxv
            exact evalHookList_eq_zero_of_slice2_dup u v w IL hp1 hnd2 hp2 (by omega) (by rw [hIL_lt p hp2, hIL_idx,
              hpx])
          · obtain ⟨p, hp1, hp2, hpx⟩ := (hu3 _).mp hxw
            exact evalHookList_eq_zero_of_slice3_dup u v w IL hp1 hnd3 hp2 (by omega) (by rw [hIL_lt p hp2, hIL_idx,
              hpx])
        · simp only [eq_false hpr, ↓reduceIte]; have hrev : (t :: Irev).reverse = Irev.reverse ++ [t] := by simp
          have hget_ext : ∀ p < idx + 1, (t :: Irev).reverse.getD p 0 = if p < idx then Irev.reverse.getD p 0 else t :=
            fun p hp => by
              rw [hrev]; split_ifs with hlt
              · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hlen,
                hlt] : p < Irev.reverse.length)]
              · rw [show p = idx by omega]; simp [List.getD_eq_getElem?_getD, hlen]
          have hih := ih (idx + 1) (t :: Irev) (if κ ≤ idx then u.getD t [] :: u1 else u1)
            (if idx < κ ∨ 2 * κ ≤ idx then v.getD t [] :: u2 else u2)
            (if idx < 2 * κ ∨ 3 * κ ≤ idx then w.getD t [] :: u3 else u3) (by omega) (by simp [hlen])
            (hook_hist_step (fun p => κ ≤ p) idx (u.getD t []) u1 _ _
              (fun p hp => by rw [hget_ext p hp]; split_ifs <;> rfl) hu1)
            (hook_hist_step (fun p => p < κ ∨ 2 * κ ≤ p) idx (v.getD t []) u2 _ _
              (fun p hp => by rw [hget_ext p hp]; split_ifs <;> rfl) hu2)
            (hook_hist_step (fun p => p < 2 * κ ∨ 3 * κ ≤ p) idx (w.getD t []) u3 _ _
              (fun p hp => by rw [hget_ext p hp]; split_ifs <;> rfl) hu3)
          dsimp only [fullTerm]; simpa only [hrev, List.append_assoc, List.singleton_append] using hih
      change (cands.map _).sum = _
      rw [List.map_congr_left fun t _ => hbody t, sum_sublist_range cands hcands_nd hcands_lt fullTerm hzero_out]
      let ePi : (Fin (rem + 1) → Fin N) ≃ Fin N × (Fin rem → Fin N) :=
        ⟨fun f => (f 0, fun p => f p.succ), fun tg => Fin.cons tg.1 tg.2,
          fun f => funext fun i => by cases i using Fin.cases <;> rfl, fun ⟨_, _⟩ => rfl⟩
      symm; rw [← Equiv.sum_comp ePi.symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun g _ => by simp [ePi, List.ofFn_succ]
private lemma list_map_val_finRange (m : Nat) : (List.finRange m).map Fin.val = List.range m := by
  apply List.ext_getElem <;> simp
private lemma list_getD_flatMap_mul {α β : Type*} (xs : List α) (f : α → List β) (m : Nat)
    (hlen : ∀ a ∈ xs, (f a).length = m) (d : β) :
    ∀ (q r : Nat) (hq : q < xs.length), r < m → (xs.flatMap f).getD (q * m + r) d = (f xs[q]).getD r d := by
  induction xs with
  | nil => intro _ _ hq; simp at hq
  | cons x xs ih =>
      intro q r hq hr; have hxlen : (f x).length = m := hlen x List.mem_cons_self; rw [List.flatMap_cons]
      cases q with
      | zero =>
          rw [zero_mul, zero_add, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hxlen]; exact hr)]
          rfl
      | succ q =>
          simp only [List.getElem_cons_succ, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_right (by rw [hxlen, Nat.succ_mul]; omega)]
          rw [show (q + 1) * m + r - (f x).length = q * m + r by rw [hxlen]; ring_nf; omega]
          simpa [List.getD_eq_getElem?_getD] using
            ih (fun a ha => hlen a (List.mem_cons_of_mem _ ha)) q r (by simp only [List.length_cons] at hq; omega) hr
private lemma sliceDet_eq_zero_of_mem_eq_zero {K : Type*} [CommRing K] {ℓ₁ ℓ₂ ℓ₃ n : Nat}
    {e : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃)} (hcard : e.card ≤ n) {J : (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃) → Fin n → K}
    {v : Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃} (hv : v ∈ e) (hz : J v = 0) : sliceDet e hcard J = 0 := by
  obtain ⟨c, hc⟩ := exists_sliceElem_eq e hv; rw [sliceDet, Matrix.det_apply']
  refine Finset.sum_eq_zero fun σ _ => mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ c) ?_)
  simp [sliceMatrix, hc, hz]
/-- **Computable Soundness:** `runHookList κ m B0 B1 B2 = f_{H_κ}((matOfIntRows B0 ⊗ B1 ⊗ B2)·M_m)` over `ℤ`. -/
theorem runHookList_eq_eval_obstructionPoly (κ m : Nat) (B0 B1 B2 : List (List ℤ)) :
    let M₀ := matOfIntRows (K := ℤ) (2 * κ + 1) (m * m) B0; let M₁ := matOfIntRows (K := ℤ) (2 * κ + 1) (m * m) B1
    let M₂ := matOfIntRows (K := ℤ) (2 * κ + 1) (m * m) B2
    runHookList κ m B0 B1 B2 = MvPolynomial.eval (tensorToPoint (mapModes M₀ M₁ M₂ (matMulTensor ℤ m m m)))
      (obstructionPoly ℤ (hookDesign κ) (hookDesign_sliceCardLe κ)) := by
  intro M₀ M₁ M₂; let n := 2 * κ + 1; let B0r := (List.range m).flatMap fun i => (List.range m).map fun j =>
    (List.range n).map fun r => (B0.getD r []).getD (i * m + j) 0
  let B1r := (List.range m).flatMap fun j => (List.range m).map fun l =>
    (List.range n).map fun r => (B1.getD r []).getD (j * m + l) 0
  let B2r := (List.range m).flatMap fun i => (List.range m).map fun l =>
    (List.range n).map fun r => (B2.getD r []).getD (i * m + l) 0
  let uF (t : Fin m × Fin m × Fin m) : Fin n → ℤ := fun r => M₀ r (finProdFinEquiv (t.1, t.2.1))
  let vF (t : Fin m × Fin m × Fin m) : Fin n → ℤ := fun r => M₁ r (finProdFinEquiv (t.2.1, t.2.2))
  let wF (t : Fin m × Fin m × Fin m) : Fin n → ℤ := fun r => M₂ r (finProdFinEquiv (t.1, t.2.2))
  have hT : ∀ a b c, mapModes M₀ M₁ M₂ (matMulTensor ℤ m m m) a b c = ∑ t : Fin m × Fin m × Fin m, uF t a * vF t b *
    wF t c :=
    fun a b c => by
      simp only [mapModes, matMulTensor, uF, vF, wF]; rw [← Equiv.sum_comp finProdFinEquiv]
      simp_rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Equiv.symm_apply_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single j _ (fun h => absurd (Finset.mem_univ _) h)]
      · refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_eq_single i _ (fun h => absurd (Finset.mem_univ _) h),
          Finset.sum_eq_single l _ (fun h => absurd (Finset.mem_univ _) h)]
        · simp [mul_assoc]
        · intro z2 _ hz2; simp [hz2.symm]
        · intro z1 _ hz1; exact Finset.sum_eq_zero fun z2 _ => by simp [hz1.symm]
      · intro y1 _ hy1; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _
        => by simp [hy1.symm]
  rw [eval_obstructionPoly_of_sumDecomp (hookDesign κ) (hookDesign_sliceCardLe κ) uF vF wF hT]
  let uL (t : Fin m × Fin m × Fin m) : List ℤ := (List.range n).map fun r => (B0.getD r []).getD (t.1.val * m +
    t.2.1.val) 0
  let vL (t : Fin m × Fin m × Fin m) : List ℤ := (List.range n).map fun r => (B1.getD r []).getD (t.2.1.val * m +
    t.2.2.val) 0
  let wL (t : Fin m × Fin m × Fin m) : List ℤ := (List.range n).map fun r => (B2.getD r []).getD (t.1.val * m +
    t.2.2.val) 0
  let nz : (Fin m × Fin m × Fin m) → Bool := fun t => (uL t).any (· != 0) && (vL t).any (· != 0) && (wL t).any (· != 0)
  let rawTriples : List (Fin m × Fin m × Fin m) :=
    (List.finRange m).flatMap fun i => (List.finRange m).flatMap fun j => (List.finRange m).map fun l => (i, j, l)
  let goodTriples := rawTriples.filter nz; have hraw_nd : rawTriples.Nodup := List.nodup_flatMap.mpr
    ⟨fun i _ => List.nodup_flatMap.mpr
      ⟨fun j _ => (List.nodup_finRange m).map fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2,
       (List.nodup_finRange m).imp fun hne => List.disjoint_left.mpr fun p hp1 hp2 => by
         simp only [List.mem_map, List.mem_finRange, true_and] at hp1 hp2
         rcases hp1 with ⟨_, rfl⟩; rcases hp2 with ⟨_, hp⟩; exact hne (Prod.mk.inj (Prod.mk.inj hp).2).1.symm⟩,
     (List.nodup_finRange m).imp fun hne => List.disjoint_left.mpr fun p hp1 hp2 => by
       simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hp1 hp2
       rcases hp1 with ⟨_, _, rfl⟩; rcases hp2 with ⟨_, _, hp⟩; exact hne (Prod.mk.inj hp).1.symm⟩
  have hgood_nd : goodTriples.Nodup := hraw_nd.filter nz
  have hmem_raw : ∀ t : Fin m × Fin m × Fin m, t ∈ rawTriples := fun ⟨i, j, l⟩ => by
    simp [rawTriples, List.mem_flatMap, List.mem_map, List.mem_finRange]
  have hget_2d : ∀ (g : Nat → Nat → List ℤ) (a b : Fin m),
      ((List.range m).flatMap fun x => (List.range m).map fun y => g x y).getD (a.val * m + b.val) [] = g a.val b.val :=
    fun g a b => by
      rw [list_getD_flatMap_mul (List.range m) _ m (fun _ _ => by simp) [] a.val b.val (by simp) b.isLt,
        list_getD_eq_getElem (d := []) _ _ (by simp [b.isLt]), List.getElem_map]; simp only [List.getElem_range]
  have hB0r : ∀ i j : Fin m, B0r.getD (i.val * m + j.val) [] = uL (i, j, j) := hget_2d _
  have hB1r : ∀ j l : Fin m, B1r.getD (j.val * m + l.val) [] = vL (j, j, l) := hget_2d _
  have hB2r : ∀ i l : Fin m, B2r.getD (i.val * m + l.val) [] = wL (i, l, l) := hget_2d _
  let allTriples := (List.range m).flatMap fun i => (List.range m).flatMap fun j => (List.range m).filterMap fun l =>
    let u := B0r.getD (i * m + j) []; let v := B1r.getD (j * m + l) []; let w := B2r.getD (i * m + l) []
    if u.any (· != 0) && v.any (· != 0) && w.any (· != 0) then some (u, v, w) else none
  have hall_eq : allTriples = goodTriples.map fun t => (uL t, vL t, wL t) := by
    have hrng : ∀ f : Nat → List (List ℤ × List ℤ × List ℤ),
        (List.range m).flatMap f = (List.finRange m).flatMap fun i => f i.val := fun f => by
      rw [← list_map_val_finRange m, List.flatMap_map]
    have hfilt_aux : ∀ (l : List (Fin m)) (p : Fin m → Bool) (f : Fin m → List ℤ × List ℤ × List ℤ),
        l.filterMap (fun x => if p x then some (f x) else none) = (l.filter p).map f := fun l p f => by
      induction l with | nil => rfl | cons x xs ih => by_cases hx : p x <;> simp [hx, ih]
    have hfiltM : ∀ i j : Fin m, ((List.range m).filterMap fun l =>
        let u := B0r.getD (i.val * m + j.val) []; let v := B1r.getD (j.val * m + l) []
        let w := B2r.getD (i.val * m + l) []
        if u.any (· != 0) && v.any (· != 0) && w.any (· != 0) then some (u, v, w) else none) =
        (((List.finRange m).map fun l => (i, j, l)).filter nz).map fun t => (uL t, vL t, wL t) := by
      intro i j; rw [← list_map_val_finRange m, List.filterMap_map, List.filter_map, List.map_map, ← hfilt_aux]
      congr 1; funext l; dsimp only [Function.comp_apply, nz]; rw [hB0r i j, hB1r j l, hB2r i l]
    dsimp only [allTriples, goodTriples, rawTriples]; rw [hrng]; simp only [hrng, List.filter_flatMap, List.map_flatMap]
    congr 1; funext i; congr 1; funext j; exact hfiltM i j
  have hrun_eq : runHookList κ m B0 B1 B2 = ∑ g : Fin (3 * κ + 1) → Fin goodTriples.length,
      evalHookList κ (allTriples.map (·.1)) (allTriples.map (·.2.1)) (allTriples.map (·.2.2))
        (List.ofFn fun p => (g p).val) := by
    let eLen : (Fin (3 * κ + 1) → Fin allTriples.length) ≃ (Fin (3 * κ + 1) → Fin goodTriples.length) :=
      Equiv.piCongrRight fun _ => finCongr (by rw [hall_eq, List.length_map])
    rw [← Equiv.sum_comp eLen]
    have hsc : (∑ g : Fin (3 * κ + 1) → Fin allTriples.length, evalHookList κ (allTriples.map (·.1))
        (allTriples.map (·.2.1)) (allTriples.map (·.2.2)) (List.ofFn fun p => (eLen g p).val)) =
        ∑ g : Fin (3 * κ + 1) → Fin allTriples.length, evalHookList κ (allTriples.map (·.1))
          (allTriples.map (·.2.1)) (allTriples.map (·.2.2)) (List.ofFn fun p => (g p).val) :=
      Finset.sum_congr rfl fun g _ => by simp [eLen]
    rw [hsc]; exact dfsList_eq_sum κ allTriples.length (allTriples.map (·.1)) (allTriples.map (·.2.1))
      (allTriples.map (·.2.2)) (3 * κ + 1) 0 [] [] [] [] (by simp) rfl (by simp) (by simp) (by simp)
  rw [hrun_eq]
  have hL_get : ∀ (B : List (List ℤ)) (idx : Nat) (r : Fin n),
      (((List.range n).map fun r' => (B.getD r' []).getD idx 0).getD r.val 0) = (B.getD r.val []).getD idx 0 := by
    intro B idx r; rw [list_getD_eq_getElem (d := 0) _ _ (by simp [r.isLt]), List.getElem_map, List.getElem_range]
  have huL_get : ∀ t (r : Fin n), (uL t).getD r.val 0 = uF t r := fun t r => by
    rw [hL_get]; simp [uF, M₀, matOfIntRows, finProdFinEquiv]; congr 2; ring
  have hvL_get : ∀ t (r : Fin n), (vL t).getD r.val 0 = vF t r := fun t r => by
    rw [hL_get]; simp [vF, M₁, matOfIntRows, finProdFinEquiv]; congr 2; ring
  have hwL_get : ∀ t (r : Fin n), (wL t).getD r.val 0 = wF t r := fun t r => by
    rw [hL_get]; simp [wF, M₂, matOfIntRows, finProdFinEquiv]; congr 2; ring
  have hkill_bad : ∀ I : ↥(hookDesign κ) → Fin m × Fin m × Fin m, (∃ p : ↥(hookDesign κ), nz (I p) = false) →
      evalDesign (hookDesign κ) (hookDesign_sliceCardLe κ) (extendZero (hookDesign κ) fun p => uF (I p))
        (extendZero (hookDesign κ) fun p => vF (I p)) (extendZero (hookDesign κ) fun p => wF (I p)) = 0 := by
    rintro I ⟨⟨p, hpH⟩, hpbad⟩; simp only [nz, Bool.and_eq_false_iff, List.any_eq_false, bne_iff_ne, ne_eq, not_not]
      at hpbad
    have hzero_vec : ∀ (kL : Fin m × Fin m × Fin m → List ℤ) (kF : Fin m × Fin m × Fin m → Fin n → ℤ)
        (hlen : ∀ t, (kL t).length = n) (hget : ∀ t (r : Fin n), (kL t).getD r.val 0 = kF t r),
        (∀ x ∈ kL (I ⟨p, hpH⟩), x = 0) → extendZero (hookDesign κ) (fun q => kF (I q)) p = 0 :=
      fun kL kF hlen hget h0 => funext fun r => by
        simp only [extendZero, hpH, ↓reduceDIte, Pi.zero_apply]
        rw [← hget _ r, list_getD_eq_getElem _ _ _ (by rw [hlen]; exact r.isLt)]; exact h0 _ (List.getElem_mem _)
    rcases hpbad with (h0 | h0) | h0
    · exact mul_eq_zero_of_left (mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ p.1)
        (sliceDet_eq_zero_of_mem_eq_zero ((hookDesign_sliceCardLe κ).1 p.1) (Finset.mem_filter.mpr ⟨hpH, rfl⟩)
          (hzero_vec uL uF (fun _ => by simp [uL]) huL_get h0))) _) _
    · exact mul_eq_zero_of_left (mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ p.2.1)
        (sliceDet_eq_zero_of_mem_eq_zero ((hookDesign_sliceCardLe κ).2.1 p.2.1) (Finset.mem_filter.mpr ⟨hpH, rfl⟩)
          (hzero_vec vL vF (fun _ => by simp [vL]) hvL_get h0)))) _
    · exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ p.2.2)
        (sliceDet_eq_zero_of_mem_eq_zero ((hookDesign_sliceCardLe κ).2.2 p.2.2) (Finset.mem_filter.mpr ⟨hpH, rfl⟩)
          (hzero_vec wL wF (fun _ => by simp [wL]) hwL_get h0)))
  let goodSubtype := { t : Fin m × Fin m × Fin m // t ∈ goodTriples }
  let eGood : Fin goodTriples.length ≃ goodSubtype :=
    Equiv.ofBijective (fun idx => ⟨goodTriples[idx.val], List.getElem_mem idx.isLt⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun a b h => Fin.ext ((List.Nodup.getElem_inj_iff hgood_nd).mp (congrArg Subtype.val h)), by
          rw [Fintype.card_fin, Fintype.card_of_subtype goodTriples.toFinset (fun _ => List.mem_toFinset),
            List.toFinset_card_of_nodup hgood_nd]⟩)
  let eMap : (Fin (3 * κ + 1) → Fin goodTriples.length) ≃ (↥(hookDesign κ) → goodSubtype) := Equiv.arrowCongr
    (hookPtEquiv κ) eGood
  let F_I (I : ↥(hookDesign κ) → Fin m × Fin m × Fin m) : ℤ :=
    evalDesign (hookDesign κ) (hookDesign_sliceCardLe κ) (extendZero (hookDesign κ) fun p => uF (I p))
      (extendZero (hookDesign κ) fun p => vF (I p)) (extendZero (hookDesign κ) fun p => wF (I p))
  let ι : (↥(hookDesign κ) → goodSubtype) → (↥(hookDesign κ) → Fin m × Fin m × Fin m) := fun J p => (J p).1
  have hsub_sum : (∑ I : ↥(hookDesign κ) → Fin m × Fin m × Fin m, F_I I) =
      ∑ J : ↥(hookDesign κ) → goodSubtype, F_I (ι J) := by
    rw [← Finset.sum_image (f := F_I) (fun x _ y _ h => funext fun p => Subtype.ext (congrFun h p))]
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun I _ hnot => ?_; apply hkill_bad I
    by_contra hall; push Not at hall
    apply hnot
    refine Finset.mem_image.mpr ⟨fun p => ⟨I p, List.mem_filter.mpr ⟨hmem_raw _, ?_⟩⟩, Finset.mem_univ _, rfl⟩
    by_contra hbf; exact hall p (Bool.eq_false_iff.mpr hbf)
  rw [hsub_sum, ← Equiv.sum_comp eMap]; refine Finset.sum_congr rfl fun g _ => ?_; rw [evalHookList_eq_evalDesign]
  refine evalDesign_congr_on_H (hookDesign_sliceCardLe κ) (fun p hp => ?_) (fun p hp => ?_) (fun p hp => ?_) <;>
    · simp only [extendZero, hp, ↓reduceDIte]; ext r; have hidx := natOfHookPt_lt (κ := κ) (p := p)
      have hget : (List.ofFn fun q : Fin (3 * κ + 1) => (g q).val).getD (natOfHookPt κ p) 0 = (g ⟨natOfHookPt κ p,
        hidx⟩).val := by
        rw [list_getD_eq_getElem _ _ _ (by simp [hidx]), List.getElem_ofFn]
      have hev : ι (eMap g) ⟨p, hp⟩ = goodTriples[(g ⟨natOfHookPt κ p, hidx⟩).val] := rfl
      rw [hget, hev, hall_eq, List.map_map, list_getD_eq_getElem (d := []) _ _ (by simp [(g _).isLt]), List.getElem_map]
      first | exact huL_get _ r | exact hvL_get _ r | exact hwL_get _ r
private lemma eval_obstructionPoly_intCast (K : Type*) [CommRing K] {ℓ₁ ℓ₂ ℓ₃ n : Nat}
    (H : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃)) (hS : SliceCardLe H n) (T : Tensor3 ℤ n n n) :
    MvPolynomial.eval (tensorToPoint (fun i j k => (T i j k : K))) (obstructionPoly K H hS) =
    ((MvPolynomial.eval (tensorToPoint T) (obstructionPoly ℤ H hS) : ℤ) : K) := by
  let f : ℤ →+* K := Int.castRingHom K; change _ = f (MvPolynomial.eval (tensorToPoint T) (obstructionPoly ℤ H hS))
  simp only [obstructionPoly, map_sum, map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X, tensorToPoint]
  refine Finset.sum_congr rfl fun φ _ => ?_
  have hs : ∀ {e : Finset (Fin ℓ₁ × Fin ℓ₂ × Fin ℓ₃)} (hc : e.card ≤ n) (g : H → Fin n),
      f (sliceDet e hc (extendZero H fun v => stdBasisVec (g v))) =
        sliceDet e hc (extendZero H fun v => stdBasisVec (g v)) := fun hc g => by
    simp only [sliceDet, RingHom.map_det]; congr 1; ext r c
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, sliceMatrix, extendZero]; split_ifs <;> simp [stdBasisVec]
  simp only [evalBasis, evalDesign, map_mul, map_prod, hs]; rfl
/-- Explicit `3 × 4` witnessing matrices `(B_H1_0, B_H1_1, B_H1_2)` giving `f_{H_1}(B · M_2) = 4`. -/
def B_H1_0 : List (List ℤ) := [[0, 1, 1, 0], [0, 1, 0, 0], [0, 0, 0, 1]]
/-- Second mode witness matrix `B_H1_1` for `f_{H_1}(B · M_2) = 4`. -/
def B_H1_1 : List (List ℤ) := [[1, 0, 0, 1], [0, 0, 1, 1], [1, 0, 0, 0]]
/-- Third mode witness matrix `B_H1_2` for `f_{H_1}(B · M_2) = 4`. -/
def B_H1_2 : List (List ℤ) := [[0, 1, 1, 0], [0, 0, 0, 1], [1, 0, 1, 0]]
/-- Explicit `5 × 9` witnessing matrices `(B_H2_0, B_H2_1, B_H2_2)` giving `f_{H_2}(B · M_3) = 56`. -/
def B_H2_0 : List (List ℤ) :=
  [[1,1,1,0,0,0,0,0,0],[0,1,0,0,0,0,0,0,0],[0,0,0,0,0,0,1,0,0],[0,0,0,1,0,0,0,0,0],[1,0,0,0,0,0,0,0,0]]
/-- Second mode witness matrix `B_H2_1` for `f_{H_2}(B · M_3) = 56`. -/
def B_H2_1 : List (List ℤ) :=
  [[1,1,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0,0],[0,0,1,0,0,0,0,0,0],[0,0,0,1,0,0,0,0,0],[0,1,0,0,0,0,0,0,0]]
/-- Third mode witness matrix `B_H2_2` for `f_{H_2}(B · M_3) = 56`. -/
def B_H2_2 : List (List ℤ) :=
  [[1,0,1,0,0,0,1,0,0],[0,0,0,0,0,0,1,0,0],[0,0,0,1,0,0,0,0,0],[1,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0,0]]
/-- Choice-free `decide` witness verifying `f_{H_1}((B_H1_0 ⊗ B_H1_1 ⊗ B_H1_2) · M_2) = 4`. -/
theorem runHookList_H1_eq_four : runHookList 1 2 B_H1_0 B_H1_1 B_H1_2 = 4 := by decide
/-- Choice-free `decide` witness verifying `f_{H_2}((B_H2_0 ⊗ B_H2_1 ⊗ B_H2_2) · M_3) = 56`. -/
theorem runHookList_H2_eq_56 : runHookList 2 3 B_H2_0 B_H2_1 B_H2_2 = 56 := by decide
private def matMulWitness (R : Type*) [CommRing R] (κ m : Nat) (B0 B1 B2 : List (List ℤ)) :
    Tensor3 R (2 * κ + 1) (2 * κ + 1) (2 * κ + 1) :=
  mapModes (matOfIntRows (K := R) (2 * κ + 1) (m * m) B0) (matOfIntRows (K := R) (2 * κ + 1) (m * m) B1)
    (matOfIntRows (K := R) (2 * κ + 1) (m * m) B2) (matMulTensor R m m m)
private lemma hookDesign_matMul_lb_of_runHookList (K : Type*) [Field K] [CharZero K]
    (κ m : Nat) (B0 B1 B2 : List (List ℤ)) (hrun : runHookList κ m B0 B1 B2 ≠ 0) :
    MvPolynomial.eval (tensorToPoint (matMulWitness K κ m B0 B1 B2))
        (obstructionPoly K (hookDesign κ) (hookDesign_sliceCardLe κ)) = (runHookList κ m B0 B1 B2 : K) ∧
      3 * κ + 1 ≤ curveBorderRank (matMulTensor K m m m) ∧
      3 * κ + 1 ≤ zariskiBorderRank (matMulTensor K m m m) ∧ 3 * κ + 1 ≤ bilinearRank (matMulTensor K m m m) := by
  have hev_eq : matMulWitness K κ m B0 B1 B2 = fun i j k => ((matMulWitness ℤ κ m B0 B1 B2 i j k : ℤ) : K) := by
    ext i j k; simp only [matMulWitness, mapModes, matOfIntRows, matMulTensor, Int.cast_sum, Int.cast_mul]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
  have heval_K : MvPolynomial.eval (tensorToPoint (matMulWitness K κ m B0 B1 B2))
      (obstructionPoly K (hookDesign κ) (hookDesign_sliceCardLe κ)) = (runHookList κ m B0 B1 B2 : K) := by
    rw [hev_eq, eval_obstructionPoly_intCast]
    exact congrArg (fun z : ℤ => (z : K)) (runHookList_eq_eval_obstructionPoly κ m B0 B1 B2).symm
  have hne : MvPolynomial.eval (tensorToPoint (matMulWitness K κ m B0 B1 B2))
      (obstructionPoly K (hookDesign κ) (hookDesign_sliceCardLe κ)) ≠ 0 := by
    rw [heval_K]; exact Int.cast_ne_zero.mpr hrun
  have : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective
  obtain ⟨hc, hz, _⟩ := hookDesign_borderRank_lb_of_eval_ne_zero κ hne
  exact ⟨heval_K, hc.trans (curveBorderRank_mapModes_le _ _ _ _), hz.trans (zariskiBorderRank_mapModes_le _ _ _ _),
    (hc.trans (curveBorderRank_mapModes_le _ _ _ _)).trans (curveBorderRank_le_bilinearRank _)⟩
/-- **Valid `H_1` Witness (`M_2`):** `f_{H_1}(B·M_2) = 4 ≠ 0` gives `4 ≤ R̲(M_2)` over every `[Field K] [CharZero
  K]`. -/
theorem eval_obstructionPoly_H1_matMul2 (K : Type*) [Field K] [CharZero K] :
    MvPolynomial.eval (tensorToPoint (mapModes (matOfIntRows (K := K) 3 4 B_H1_0)
        (matOfIntRows (K := K) 3 4 B_H1_1) (matOfIntRows (K := K) 3 4 B_H1_2)
        (matMulTensor K 2 2 2))) (obstructionPoly K (hookDesign 1) (hookDesign_sliceCardLe 1)) = 4 ∧
      4 ≤ curveBorderRank (matMulTensor K 2 2 2) ∧ 4 ≤ zariskiBorderRank (matMulTensor K 2 2 2) ∧
      4 ≤ bilinearRank (matMulTensor K 2 2 2) := by
  have h := hookDesign_matMul_lb_of_runHookList K 1 2 B_H1_0 B_H1_1 B_H1_2 (by rw [runHookList_H1_eq_four]; decide)
  rw [runHookList_H1_eq_four] at h; simpa [matMulWitness] using h
/-- **Valid `H_2` Witness (`M_3`):** `f_{H_2}(B·M_3) = 56 ≠ 0` gives `7 ≤ R̲(M_3)` (contrasting with `H_4`
  vanishing). -/
theorem eval_obstructionPoly_H2_matMul3 (K : Type*) [Field K] [CharZero K] :
    MvPolynomial.eval (tensorToPoint (mapModes (matOfIntRows (K := K) 5 9 B_H2_0)
        (matOfIntRows (K := K) 5 9 B_H2_1) (matOfIntRows (K := K) 5 9 B_H2_2)
        (matMulTensor K 3 3 3))) (obstructionPoly K (hookDesign 2) (hookDesign_sliceCardLe 2)) = 56 ∧
      7 ≤ curveBorderRank (matMulTensor K 3 3 3) ∧ 7 ≤ zariskiBorderRank (matMulTensor K 3 3 3) ∧
      7 ≤ bilinearRank (matMulTensor K 3 3 3) := by
  have h := hookDesign_matMul_lb_of_runHookList K 2 3 B_H2_0 B_H2_1 B_H2_2 (by rw [runHookList_H2_eq_56]; decide)
  rw [runHookList_H2_eq_56] at h; simpa [matMulWitness] using h

end PNP.BurgisserIkenmeyerHookWitnesses
