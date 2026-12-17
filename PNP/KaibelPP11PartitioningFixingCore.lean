/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.KaibelPP11FixingGeometryCore
import PNP.FaenzaK08SCIProjectionTheorem
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Partitioning Orbitope Fixing Structure, Proposition 1, and Theorem 3

This module formalizes Sections 4.1 and 4.2 of Volker Kaibel, Matthias Peinhardt, and Marc E.
Pfetsch, *"Orbitopal Fixing"*, *Discrete Optimization* **8**(4):595–610 (2011)
(`doi:10.1016/j.disopt.2011.07.001`; IPCO XII, *LNCS* **4513**, pp. 86–100, 2007,
`doi:10.1007/978-3-540-72792-7_7`; `arXiv:math/0611531v5`), directly over Wave-99
`PNP.FaenzaK08SCIProjectionTheorem` (`O^{=}_{p,q} = Q^{=}_{p,q}`):

1. **Valid Partitioning Fixing Pairs & Remarks 2–3 (`Section 4`):**
   - Defines `ValidPartFix p q I₀ I₁` (`P1`/`P2`), proves `ValidPartFix.disjoint`, `Remark 2`
     (`isPartitioningMatrix_mem_cubeFace`), and `Remark 3` (`fixOne_mem_iff_row_setminus`).
2. **Frontier Recursion `α_i`, Jump Set `Γ`, Row Minima `μ_i`, and `Remark 4` (`Section 4.1`):**
   - Defines `alphaVal`, `gammaSet`, `muVal`, `shiftedColSet`, and constructs the explicit `GridPath`
     `alphaShiftPath` proving `FaenzaK08SCIProjectionTheorem.IsShiftedColumnFor` directly
     (`remark4_shiftedCol`).
   - Proves `Lemma 2` (`lemma2_no_one_gt_alpha`), `Lemma 3` (`witnessXStar_mem`), and
     `Proposition 1` (`prop1_empty_iff`, `prop1_exact_fix`).
3. **Affine Hull & Sequential-vs-Simultaneous Hierarchy (`Section 4.2`, `Theorem 3`):**
   - Proves `affHull_partitioningOrbitope` (`aff(O^{=}_{p,q}) = {x : ∀ i, x(row_i) = 1}`,
     `dim = |I_{p,q}| - p`).
   - Defines the exact rational inequality systems `SSCI` (`ssciConstraint`) and `SCI`
     (`sciConstraint`) and proves both parts of `Theorem 3`: strict separations on `F¹`, `F²`,
     and `F³ = F¹` (`thm3_part1_separations`), and completeness of affine-hull sequential fixing
     `Fix^{aff(O^{=})}_F(SSCI) = Fix_F(O^{=}_{p,q})` for every cube face `F`
     (`thm3_part2_aff_ssci_eq_sim`).
-/

set_option autoImplicit false

open scoped BigOperators
open PNP.RationalPolyhedronBitSizeCore
open PNP.FaenzaK08OrbitopeDigraphCore
open PNP.FaenzaK08ExtendedFormulationCore
open PNP.FaenzaK08SCIProjectionTheorem
open PNP.KaibelPP11FixingGeometryCore

namespace PNP.KaibelPP11PartitioningFixingCore

/-! ## Section 1: Valid Partitioning Fixing Pairs `(P1)/(P2)` and Remarks 2–3 -/

section ValidFixingPairs

/-- Properties `(P1)` and `(P2)` (Section 4, p. 7) for fixing subsets `I₀, I₁ ⊆ I_{p,q}`:
`(P1)` at most `q(i) - 1` entries in `row_i` are fixed to `0`;
`(P2)` fixing `(i, j)` to `1` already has all other entries of `row_i` fixed to `0`. -/
def ValidPartFix (p q : ℕ) (I₀ I₁ : Finset (Idx p q)) : Prop :=
  (∀ i, 1 ≤ i → i ≤ p → (I₀ ∩ rowSet p q i).card ≤ qBound q i - 1) ∧
  (∀ e ∈ I₁, ∀ e' ∈ rowSet p q e.row, e' ≠ e → e' ∈ I₀)

/-- Properties `(P1)` and `(P2)` imply `Disjoint I₀ I₁` (when `1 ≤ q`). -/
theorem ValidPartFix.disjoint {p q : ℕ} (hq : 1 ≤ q) {I₀ I₁ : Finset (Idx p q)}
    (hvalid : ValidPartFix p q I₀ I₁) : Disjoint I₀ I₁ := by
  rw [Finset.disjoint_left]
  intro e he0 he1
  have hsub : rowSet p q e.row ⊆ I₀ ∩ rowSet p q e.row := by
    intro e' he'
    refine Finset.mem_inter.mpr ⟨?_, he'⟩
    by_cases heq : e' = e
    · subst heq; exact he0
    · exact hvalid.2 e he1 e' he' heq
  have hcard_le := Finset.card_le_card hsub
  rw [card_rowSet e.row_pos e.row_le] at hcard_le
  have hP1 := hvalid.1 e.row e.row_pos e.row_le
  have hqpos : 1 ≤ qBound q e.row := by
    unfold qBound; exact le_min e.row_pos hq
  omega

/-- Every `0/1`-point in `PartitioningOrbitope p q` is an `IsPartitioningMatrix p q`. -/
theorem partitioningOrbitope_binary_eq (p q : ℕ) :
    PartitioningOrbitope p q ∩ binaryPoints (Idx p q) =
      {x : Idx p q → ℚ | IsPartitioningMatrix p q x} := by
  ext x
  constructor
  · rintro ⟨hxP, hxbin⟩
    have hsub : {z : Idx p q → ℚ | IsPartitioningMatrix p q z} ⊆ Cube (Idx p q) :=
      fun z hz e => isPackingMatrix_bounds hz.1 e
    exact (mem_convexHull_binary_eq hsub hxbin).mp hxP
  · intro hx
    refine ⟨subset_convexHull ℚ _ hx, fun e => hx.1.1 e⟩

/-- **Remark 2 (Kaibel–Peinhardt–Pfetsch 2011, p. 7):** Under `(P2)`, any vertex `x` of
`O^{=}_{p,q}` satisfying `x_e = 0` for all `e ∈ I₀` automatically lies in `cubeFace I₀ I₁`. -/
theorem isPartitioningMatrix_mem_cubeFace {p q : ℕ} {I₀ I₁ : Finset (Idx p q)}
    (hP2 : ∀ e ∈ I₁, ∀ e' ∈ rowSet p q e.row, e' ≠ e → e' ∈ I₀)
    {x : Idx p q → ℚ} (hx : IsPartitioningMatrix p q x) (hzero : ∀ e ∈ I₀, x e = 0) :
    x ∈ cubeFace I₀ I₁ := by
  refine ⟨fun e => isPackingMatrix_bounds hx.1 e, hzero, fun e he1 => ?_⟩
  have hrow := hx.2 e.row e.row_pos e.row_le
  have he_mem : e ∈ rowSet p q e.row := mem_rowSet.mpr rfl
  rw [← Finset.add_sum_erase _ _ he_mem] at hrow
  have hrest : ∑ e' ∈ (rowSet p q e.row).erase e, x e' = 0 := by
    refine Finset.sum_eq_zero fun e' he' => ?_
    rw [Finset.mem_erase] at he'
    exact hzero e' (hP2 e he1 e' he'.2 he'.1)
  linarith

/-- **Remark 3 (Kaibel–Peinhardt–Pfetsch 2011, p. 8):** When `Fix_F(O^{=}_{p,q}) ≠ ∅`, an entry
`(i, j)` belongs to `I₁⋆` iff every other entry of `row_i` belongs to `I₀⋆`. -/
theorem fixOne_mem_iff_row_setminus {p q : ℕ} {I₀ I₁ : Finset (Idx p q)}
    (_hne : (PartitioningOrbitope p q ∩ cubeFace I₀ I₁ ∩ binaryPoints (Idx p q)).Nonempty)
    (e : Idx p q) :
    e ∈ fixOne (PartitioningOrbitope p q) (cubeFace I₀ I₁) ↔
      ∀ e' ∈ rowSet p q e.row, e' ≠ e →
        e' ∈ fixZero (PartitioningOrbitope p q) (cubeFace I₀ I₁) := by
  rw [mem_fixOne]
  constructor
  · intro h1 e' he'mem hne'
    rw [mem_fixZero]
    intro x hx
    have hxP : IsPartitioningMatrix p q x :=
      ((partitioningOrbitope_binary_eq p q).subset ⟨hx.1.1, hx.2⟩)
    exact row_unique_one hxP.1.1 hxP.1.2.1 (mem_rowSet.mp he'mem).symm
      (Ne.symm hne') (h1 x hx)
  · intro hall x hx
    have hxP : IsPartitioningMatrix p q x :=
      ((partitioningOrbitope_binary_eq p q).subset ⟨hx.1.1, hx.2⟩)
    have hrow := hxP.2 e.row e.row_pos e.row_le
    have he_mem : e ∈ rowSet p q e.row := mem_rowSet.mpr rfl
    rw [← Finset.add_sum_erase _ _ he_mem] at hrow
    have hrest : ∑ e' ∈ (rowSet p q e.row).erase e, x e' = 0 := by
      refine Finset.sum_eq_zero fun e' he' => ?_
      rw [Finset.mem_erase] at he'
      exact mem_fixZero.mp (hall e' he'.2 he'.1) x hx
    linarith

end ValidFixingPairs

/-! ## Section 2: `α_i(I₀)`, `Γ(I₀)`, `μ_i(I₀)`, `Remark 4`, Lemmas 2–3, and Proposition 1 -/

section StructuralResults

/-- Boolean membership test in `I₀ : Finset (Idx p q)` at arbitrary `(i, j) : ℕ × ℕ`. -/
def idxMem (p q : ℕ) (I₀ : Finset (Idx p q)) (i j : ℕ) : Bool :=
  if h : 1 ≤ i ∧ i ≤ p ∧ 1 ≤ j ∧ j ≤ i ∧ j ≤ q then
    decide (⟨i, j, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩ ∈ I₀)
  else false

/-- `idxMem` equals `true` at `e : Idx p q` iff `e ∈ I₀`. -/
theorem idxMem_eq_true_iff {p q : ℕ} {I₀ : Finset (Idx p q)} {e : Idx p q} :
    idxMem p q I₀ e.row e.col = true ↔ e ∈ I₀ := by
  unfold idxMem
  split_ifs with h
  · simp only [decide_eq_true_eq]
  · exact False.elim (h ⟨e.row_pos, e.row_le, e.col_pos, e.col_le_row, e.col_le_q⟩)

/-- `idxMem` equals `true` at coordinates `(i, j)` iff `(i, j) ∈ I_{p,q}` and belongs to `I₀`. -/
theorem idxMem_spec {p q : ℕ} {I₀ : Finset (Idx p q)} {i j : ℕ} :
    idxMem p q I₀ i j = true ↔
      ∃ h : 1 ≤ i ∧ i ≤ p ∧ 1 ≤ j ∧ j ≤ i ∧ j ≤ q,
        (⟨i, j, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩ : Idx p q) ∈ I₀ := by
  unfold idxMem
  split_ifs with h
  · simp [h]
  · simp [h]

/-- Recursive frontier `α_i(I₀)` (Section 4.1, p. 8): `α₁ = 1`, and for `i ≥ 2`,
`α_i = α_{i-1}` if `α_{i-1} = q(i)` or `(i, α_{i-1} + 1) ∈ I₀`, else `α_{i-1} + 1`. -/
def alphaVal (p q : ℕ) (I₀ : Finset (Idx p q)) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | i + 2 =>
    let prev := alphaVal p q I₀ (i + 1)
    if prev = qBound q (i + 2) ∨ idxMem p q I₀ (i + 2) (prev + 1) = true then prev else prev + 1

/-- Jump set `Γ(I₀) := {i ∈ [p] : i ≥ 2, α_i = α_{i-1} + 1} ∪ {1}` (Section 4.1, p. 8). -/
def gammaSet (p q : ℕ) (I₀ : Finset (Idx p q)) : Finset ℕ :=
  (Finset.Icc 1 p).filter fun i =>
    i = 1 ∨ (2 ≤ i ∧ alphaVal p q I₀ i = alphaVal p q I₀ (i - 1) + 1)

/-- Row minimum `μ_i(I₀) := min {j ∈ [q(i)] : (i, j) ∉ I₀}` (with fallback `q(i) + 1` if empty). -/
def muVal (p q : ℕ) (I₀ : Finset (Idx p q)) (i : ℕ) : ℕ :=
  let cols := (Finset.Icc 1 (qBound q i)).filter fun j => !idxMem p q I₀ i j
  if h : cols.Nonempty then cols.min' h else qBound q i + 1

/-- Shifted column candidate set `S_i(I₀) = {(k, α_k(I₀) + 1) : k ∈ [i] \ Γ(I₀)}` (Remark 4). -/
def shiftedColSet (p q : ℕ) (I₀ : Finset (Idx p q)) (i : ℕ) : Finset (Idx p q) :=
  Finset.univ.filter fun e =>
    e.row ≤ i ∧ e.row ∉ gammaSet p q I₀ ∧ e.col = alphaVal p q I₀ e.row + 1

/-- `1 ≤ alphaVal p q I₀ i` for all `i ≥ 1`. -/
theorem alphaVal_pos (p q : ℕ) (I₀ : Finset (Idx p q)) :
    ∀ {i : ℕ}, 1 ≤ i → 1 ≤ alphaVal p q I₀ i
  | 0, h => by omega
  | 1, _ => le_rfl
  | i + 2, _ => by
    have ih := alphaVal_pos p q I₀ (i := i + 1) (by omega)
    dsimp only [alphaVal]
    split_ifs <;> omega

/-- `alphaVal p q I₀ i ≤ qBound q i` for all `1 ≤ i ≤ p` when `1 ≤ q`. -/
theorem alphaVal_le_qBound (p q : ℕ) (I₀ : Finset (Idx p q)) (hq : 1 ≤ q) :
    ∀ {i : ℕ}, 1 ≤ i → alphaVal p q I₀ i ≤ qBound q i
  | 0, h => by omega
  | 1, _ => by unfold qBound; simp only [alphaVal]; omega
  | i + 2, _ => by
    have ih := alphaVal_le_qBound p q I₀ hq (i := i + 1) (by omega)
    have hqb : qBound q (i + 1) ≤ qBound q (i + 2) := by unfold qBound; omega
    dsimp only [alphaVal]
    split_ifs with h <;> omega

/-- Single-step difference of `alphaVal`: `α_{i+1} = α_i` or `α_{i+1} = α_i + 1` for `i ≥ 1`. -/
theorem alphaVal_step (p q : ℕ) (I₀ : Finset (Idx p q)) {i : ℕ} (hi : 1 ≤ i) :
    alphaVal p q I₀ (i + 1) = alphaVal p q I₀ i ∨
    alphaVal p q I₀ (i + 1) = alphaVal p q I₀ i + 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  dsimp only [alphaVal]
  split_ifs <;> [left; right] <;> rfl

/-- Monotonicity of `alphaVal`: `1 ≤ i₁ ≤ i₂ → α_{i₁} ≤ α_{i₂}`. -/
theorem alphaVal_mono (p q : ℕ) (I₀ : Finset (Idx p q)) {i₁ i₂ : ℕ}
    (h1 : 1 ≤ i₁) (h12 : i₁ ≤ i₂) : alphaVal p q I₀ i₁ ≤ alphaVal p q I₀ i₂ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12
  induction d with
  | zero => exact le_rfl
  | succ k ih =>
    have hle := ih (Nat.le_add_right i₁ k)
    have hstep := alphaVal_step p q I₀ (i := i₁ + k) (by omega)
    rw [Nat.add_assoc] at hstep
    rcases hstep with heq | hinc <;> omega

/-- `alphaVal p q I₀ i ≤ i` for `1 ≤ i` and `1 ≤ q`. -/
theorem alphaVal_le_row (p q : ℕ) (I₀ : Finset (Idx p q)) (hq : 1 ≤ q) {i : ℕ} (hi : 1 ≤ i) :
    alphaVal p q I₀ i ≤ i :=
  le_trans (alphaVal_le_qBound p q I₀ hq hi) (Nat.min_le_left i q)

/-- `alphaVal p q I₀ i ≤ q` for `1 ≤ i` and `1 ≤ q`. -/
theorem alphaVal_le_q (p q : ℕ) (I₀ : Finset (Idx p q)) (hq : 1 ≤ q) {i : ℕ} (hi : 1 ≤ i) :
    alphaVal p q I₀ i ≤ q :=
  le_trans (alphaVal_le_qBound p q I₀ hq hi) (Nat.min_le_right i q)

/-- Characterization of `i ∈ gammaSet p q I₀` for `1 ≤ i ≤ p`. -/
theorem mem_gammaSet {p q : ℕ} {I₀ : Finset (Idx p q)} {i : ℕ} :
    i ∈ gammaSet p q I₀ ↔
      1 ≤ i ∧ i ≤ p ∧ (i = 1 ∨ (2 ≤ i ∧ alphaVal p q I₀ i = alphaVal p q I₀ (i - 1) + 1)) := by
  simp [gammaSet, Finset.mem_Icc, and_assoc]

/-- When `2 ≤ i ≤ p` and `i ∉ gammaSet p q I₀`, `alphaVal p q I₀ i = alphaVal p q I₀ (i - 1)`. -/
theorem alphaVal_eq_pred_of_not_mem_gamma {p q : ℕ} {I₀ : Finset (Idx p q)} {i : ℕ}
    (hi2 : 2 ≤ i) (hip : i ≤ p) (hnot : i ∉ gammaSet p q I₀) :
    alphaVal p q I₀ i = alphaVal p q I₀ (i - 1) := by
  have hst := alphaVal_step p q I₀ (i := i - 1) (by omega)
  have heq_idx : i - 1 + 1 = i := by omega
  rw [heq_idx] at hst
  rcases hst with heq | hinc
  · exact heq
  · exfalso
    exact hnot (mem_gammaSet.mpr ⟨by omega, hip, Or.inr ⟨hi2, hinc⟩⟩)

/-- For `i ≥ 2` not in `Γ(I₀)` with `α_i < q(i)`, `(i, α_i + 1) ∈ I₀`. -/
theorem not_mem_gamma_mem_I0 {p q : ℕ} {I₀ : Finset (Idx p q)} (_hq : 1 ≤ q) {i : ℕ}
    (hi2 : 2 ≤ i) (hip : i ≤ p) (hnot : i ∉ gammaSet p q I₀)
    (hlt : alphaVal p q I₀ i < qBound q i) :
    idxMem p q I₀ i (alphaVal p q I₀ i + 1) = true := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi2
  have hstep : alphaVal p q I₀ (k + 2) = alphaVal p q I₀ (k + 1) :=
    alphaVal_eq_pred_of_not_mem_gamma hi2 hip hnot
  have hstep' := hstep
  dsimp only [alphaVal] at hstep'
  split_ifs at hstep' with hcond
  · rcases hcond with heq | hmem
    · exfalso; rw [hstep, heq] at hlt; omega
    · rw [hstep]; exact hmem
  · omega

/-- Prefix invariance of `alphaVal`: if `I₀` and `I₀'` agree on rows `2..k`, then
`alphaVal p q I₀ k = alphaVal p q I₀' k`. -/
theorem alphaVal_eq_of_prefix_agree {p q : ℕ} {I₀ I₀' : Finset (Idx p q)} (k : ℕ)
    (hagree : ∀ e : Idx p q, e.row ≤ k → (e ∈ I₀ ↔ e ∈ I₀')) :
    alphaVal p q I₀ k = alphaVal p q I₀' k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ r =>
      have ihm := ih fun e he => hagree e (by omega)
      have him : ∀ j, idxMem p q I₀ (r + 2) j = idxMem p q I₀' (r + 2) j := by
        intro j
        apply Bool.eq_iff_iff.mpr
        simp only [idxMem_spec]
        constructor
        · rintro ⟨h, hm⟩; exact ⟨h, (hagree _ (le_rfl : (r + 2) ≤ r + 2)).mp hm⟩
        · rintro ⟨h, hm⟩; exact ⟨h, (hagree _ (le_rfl : (r + 2) ≤ r + 2)).mpr hm⟩
      dsimp only [alphaVal]
      rw [ihm, him]

/-- Updating `I₀` by inserting `(s, α_s(I₀))` (`2 ≤ s ∈ Γ(I₀)`) leaves `α_i` unchanged for `i < s`
and drops `α_s` by `1` (removing `s` from `Γ`). -/
theorem alphaVal_insert_alpha {p q : ℕ} {I₀ : Finset (Idx p q)} (hq : 1 ≤ q)
    {s : ℕ} (hs2 : 2 ≤ s) (hsp : s ≤ p) (hsG : s ∈ gammaSet p q I₀) :
    let eS : Idx p q := ⟨s, alphaVal p q I₀ s, by omega, hsp,
      alphaVal_pos p q I₀ (by omega), alphaVal_le_row p q I₀ hq (by omega),
      alphaVal_le_q p q I₀ hq (by omega)⟩
    (∀ i, i < s → alphaVal p q (insert eS I₀) i = alphaVal p q I₀ i) ∧
    alphaVal p q (insert eS I₀) s = alphaVal p q I₀ s - 1 ∧
    s ∉ gammaSet p q (insert eS I₀) := by
  intro eS
  have hlt_all : ∀ i, i < s → alphaVal p q (insert eS I₀) i = alphaVal p q I₀ i := by
    intro i hi
    exact alphaVal_eq_of_prefix_agree i fun e he => by
      have hne : e ≠ eS := fun heq => by have := congrArg Idx.row heq; simp [eS] at this; omega
      simp [Finset.mem_insert, hne]
  have hs_inc : alphaVal p q I₀ s = alphaVal p q I₀ (s - 1) + 1 := by
    rcases (mem_gammaSet.mp hsG).2.2 with h1 | ⟨_, hinc⟩
    · omega
    · exact hinc
  have hpred_eq : alphaVal p q (insert eS I₀) (s - 1) = alphaVal p q I₀ (s - 1) :=
    hlt_all (s - 1) (by omega)
  have hs_eq : alphaVal p q (insert eS I₀) s = alphaVal p q I₀ (s - 1) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hs2
    have hsk : s = k + 2 := hk
    have hs1 : s - 1 = k + 1 := by omega
    have hmem : idxMem p q (insert eS I₀) (k + 2) (alphaVal p q (insert eS I₀) (k + 1) + 1) = true := by
      rw [← hs1, hpred_eq, ← hs_inc, ← hsk]
      have hmem_eS : eS ∈ insert eS I₀ := Finset.mem_insert_self eS I₀
      exact idxMem_eq_true_iff.mpr hmem_eS
    rw [hsk]
    dsimp only [alphaVal]
    simp only [Or.inr hmem, ↓reduceIte]
    rw [show k + 2 - 1 = k + 1 from rfl, ← hs1]
    exact hpred_eq
  refine ⟨hlt_all, by omega, fun hm => ?_⟩
  rcases (mem_gammaSet.mp hm).2.2 with h1 | ⟨_, hinc⟩
  · omega
  · omega

/-- Under `(P1)`, `muVal p q I₀ i` lies in `[1, qBound q i]`, `(i, muVal) ∉ I₀`, and all smaller
columns `1 ≤ j < muVal` lie in `I₀`. -/
theorem muVal_spec {p q : ℕ} (hq : 1 ≤ q) {I₀ : Finset (Idx p q)} {i : ℕ}
    (hi1 : 1 ≤ i) (hip : i ≤ p) (hP1 : (I₀ ∩ rowSet p q i).card ≤ qBound q i - 1) :
    let cols := (Finset.Icc 1 (qBound q i)).filter fun j => !idxMem p q I₀ i j
    cols.Nonempty ∧
    1 ≤ muVal p q I₀ i ∧
    muVal p q I₀ i ≤ qBound q i ∧
    idxMem p q I₀ i (muVal p q I₀ i) = false ∧
    (∀ j, 1 ≤ j → j < muVal p q I₀ i → idxMem p q I₀ i j = true) := by
  intro cols
  have hqb_pos : 1 ≤ qBound q i := by unfold qBound; exact le_min hi1 hq
  have hne : cols.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ j ∈ Finset.Icc 1 (qBound q i), idxMem p q I₀ i j = true := by
      intro j hj
      by_contra hnot
      have hjmem : j ∈ cols := Finset.mem_filter.mpr ⟨hj, by simp [hnot]⟩
      rw [hemp] at hjmem
      exact Finset.notMem_empty j hjmem
    let f : ℕ → Idx p q := fun j =>
      if h : 1 ≤ j ∧ j ≤ qBound q i then
        ⟨i, j, hi1, hip, h.1, le_trans h.2 (Nat.min_le_left i q), le_trans h.2 (Nat.min_le_right i q)⟩
      else ⟨1, 1, by omega, by omega, le_rfl, le_rfl, hq⟩
    have hsub : (Finset.Icc 1 (qBound q i)).image f ⊆ I₀ ∩ rowSet p q i := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨j, hj, rfl⟩
      rcases Finset.mem_Icc.mp hj with ⟨hj1, hjq⟩
      have hcond : 1 ≤ j ∧ j ≤ qBound q i := ⟨hj1, hjq⟩
      simp only [f, hcond]
      refine Finset.mem_inter.mpr ⟨?_, mem_rowSet.mpr rfl⟩
      exact idxMem_eq_true_iff.mp (hall j hj)
    have hinj : Set.InjOn f (Finset.Icc 1 (qBound q i)) := by
      intro a ha b hb hab
      rcases Finset.mem_Icc.mp ha with ⟨ha1, haq⟩
      rcases Finset.mem_Icc.mp hb with ⟨hb1, hbq⟩
      have hc := congrArg Idx.col hab
      have hac : 1 ≤ a ∧ a ≤ qBound q i := ⟨ha1, haq⟩
      have hbc : 1 ≤ b ∧ b ≤ qBound q i := ⟨hb1, hbq⟩
      simp only [f, hac, hbc] at hc
      exact hc
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Nat.card_Icc] at hcard
    omega
  have hmin_mem : muVal p q I₀ i ∈ cols := by
    dsimp only [muVal]
    split_ifs with hc
    · exact Finset.min'_mem _ _
    · exact False.elim (hc hne)
  rcases Finset.mem_filter.mp hmin_mem with ⟨hIcc, hnotm⟩
  rcases Finset.mem_Icc.mp hIcc with ⟨hm1, hmq⟩
  refine ⟨hne, hm1, hmq, by simpa using hnotm, fun j hj1 hjlt => ?_⟩
  by_contra hfalse
  have hjmem : j ∈ cols :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, le_trans (le_of_lt hjlt) hmq⟩, by simp [hfalse]⟩
  have hle : muVal p q I₀ i ≤ j := by
    dsimp only [muVal]
    split_ifs with hc
    · exact Finset.min'_le _ j hjmem
    · exact False.elim (hc hne)
  omega

/-- Phase-1 zero set `I₀ ∪ {(i, j) : α_i(I₀) < j}` constructed in Step 1 of Algorithm 1. -/
def phase1ZeroSet (p q : ℕ) (I₀ : Finset (Idx p q)) : Finset (Idx p q) :=
  I₀ ∪ Finset.univ.filter fun e => alphaVal p q I₀ e.row < e.col

/-- When `i ∈ Γ(I₀)` and `μ_i(I₀) < α_i(I₀)`, neither `(i, μ_i)` nor `(i, α_i)` lies in
`phase1ZeroSet p q I₀`, so `|(I₀ ∪ {j > α_i}) ∩ row_i| ≤ q(i) - 2 < q(i) - 1`. -/
theorem gamma_lt_phase1Card_lt {p q : ℕ} (hq : 1 ≤ q) {I₀ : Finset (Idx p q)} {i : ℕ}
    (hi1 : 1 ≤ i) (hip : i ≤ p) (hP1 : (I₀ ∩ rowSet p q i).card ≤ qBound q i - 1)
    (hgam : i ∈ gammaSet p q I₀) (hlt : muVal p q I₀ i < alphaVal p q I₀ i) :
    (phase1ZeroSet p q I₀ ∩ rowSet p q i).card + 2 ≤ qBound q i := by
  have hms := muVal_spec hq hi1 hip hP1
  have hal := alphaVal_le_qBound p q I₀ hq hi1
  let eM : Idx p q := ⟨i, muVal p q I₀ i, hi1, hip, hms.2.1,
    le_trans hms.2.2.1 (Nat.min_le_left i q), le_trans hms.2.2.1 (Nat.min_le_right i q)⟩
  let eA : Idx p q := ⟨i, alphaVal p q I₀ i, hi1, hip, alphaVal_pos p q I₀ hi1,
    alphaVal_le_row p q I₀ hq hi1, alphaVal_le_q p q I₀ hq hi1⟩
  have hnotA : idxMem p q I₀ i (alphaVal p q I₀ i) = false := by
    rcases (mem_gammaSet.mp hgam).2.2 with rfl | ⟨hi2, hinc⟩
    · have hqb : qBound q 1 = 1 := by unfold qBound; omega
      have ha1 : alphaVal p q I₀ 1 = 1 := rfl
      omega
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hi2
      have hsk : i = k + 2 := hk
      have hs1 : i - 1 = k + 1 := by omega
      have hstep : alphaVal p q I₀ (k + 2) = alphaVal p q I₀ (k + 1) + 1 := by
        rw [← hsk, ← hs1]; exact hinc
      dsimp only [alphaVal] at hstep
      split_ifs at hstep with hcond
      · omega
      · simp only [not_or, Bool.not_eq_true] at hcond
        rw [hinc, hs1, hsk]; exact hcond.2
  have heM_not : eM ∉ phase1ZeroSet p q I₀ := by
    intro hm
    rcases Finset.mem_union.mp hm with hm0 | hfilt
    · have ht := idxMem_eq_true_iff.mpr hm0
      dsimp [eM] at ht; rw [hms.2.2.2.1] at ht; cases ht
    · have hf := (Finset.mem_filter.mp hfilt).2
      dsimp [eM] at hf; omega
  have heA_not : eA ∉ phase1ZeroSet p q I₀ := by
    intro hm
    rcases Finset.mem_union.mp hm with hm0 | hfilt
    · have ht := idxMem_eq_true_iff.mpr hm0
      dsimp [eA] at ht; rw [hnotA] at ht; cases ht
    · have hf := (Finset.mem_filter.mp hfilt).2
      dsimp [eA] at hf; omega
  have hne : eM ≠ eA := fun h => by have hc := congrArg Idx.col h; dsimp [eM, eA] at hc; omega
  have hsub : phase1ZeroSet p q I₀ ∩ rowSet p q i ⊆ ((rowSet p q i).erase eM).erase eA := by
    intro u hu
    rcases Finset.mem_inter.mp hu with ⟨hu0, hur⟩
    exact Finset.mem_erase.mpr ⟨fun h => heA_not (h ▸ hu0),
      Finset.mem_erase.mpr ⟨fun h => heM_not (h ▸ hu0), hur⟩⟩
  have heM_row : eM ∈ rowSet p q i := mem_rowSet.mpr rfl
  have heM_erase : eA ∈ (rowSet p q i).erase eM :=
    Finset.mem_erase.mpr ⟨hne.symm, mem_rowSet.mpr rfl⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem heM_erase, Finset.card_erase_of_mem heM_row,
    card_rowSet hi1 hip] at hcard
  have hqb_ge2 : 2 ≤ qBound q i := by omega
  omega

/-- Under `(P1)`, `(phase1ZeroSet p q I₀ ∩ row_i).card = q(i) - 1` iff every entry of `row_i`
other than `(i, μ_i(I₀))` belongs to `phase1ZeroSet p q I₀`. -/
theorem phase1ZeroSet_card_eq_iff {p q : ℕ} (hq : 1 ≤ q) {I₀ : Finset (Idx p q)} {i : ℕ}
    (hi1 : 1 ≤ i) (hip : i ≤ p) (hP1 : (I₀ ∩ rowSet p q i).card ≤ qBound q i - 1)
    (hle : muVal p q I₀ i ≤ alphaVal p q I₀ i) :
    (phase1ZeroSet p q I₀ ∩ rowSet p q i).card = qBound q i - 1 ↔
      ∀ e ∈ rowSet p q i, e.col ≠ muVal p q I₀ i → e ∈ phase1ZeroSet p q I₀ := by
  have hms := muVal_spec hq hi1 hip hP1
  let eM : Idx p q := ⟨i, muVal p q I₀ i, hi1, hip, hms.2.1,
    le_trans hms.2.2.1 (Nat.min_le_left i q), le_trans hms.2.2.1 (Nat.min_le_right i q)⟩
  have heM_row : eM ∈ rowSet p q i := mem_rowSet.mpr rfl
  have heM_not : eM ∉ phase1ZeroSet p q I₀ := by
    intro hm
    rcases Finset.mem_union.mp hm with hm0 | hfilt
    · have ht := idxMem_eq_true_iff.mpr hm0
      dsimp [eM] at ht; rw [hms.2.2.2.1] at ht; cases ht
    · have hf := (Finset.mem_filter.mp hfilt).2
      dsimp [eM] at hf; omega
  have hsub : phase1ZeroSet p q I₀ ∩ rowSet p q i ⊆ (rowSet p q i).erase eM := by
    intro u hu
    rcases Finset.mem_inter.mp hu with ⟨hu0, hur⟩
    exact Finset.mem_erase.mpr ⟨fun h => heM_not (h ▸ hu0), hur⟩
  constructor
  · intro hcard e he hne
    have heq : phase1ZeroSet p q I₀ ∩ rowSet p q i = (rowSet p q i).erase eM :=
      Finset.eq_of_subset_of_card_le hsub (by
        rw [Finset.card_erase_of_mem heM_row, card_rowSet hi1 hip]; omega)
    have hne_eM : e ≠ eM := fun h => hne (congrArg Idx.col h)
    have hin : e ∈ phase1ZeroSet p q I₀ ∩ rowSet p q i := by
      rw [heq]; exact Finset.mem_erase.mpr ⟨hne_eM, he⟩
    exact (Finset.mem_inter.mp hin).1
  · intro hall
    have hsup : (rowSet p q i).erase eM ⊆ phase1ZeroSet p q I₀ ∩ rowSet p q i := by
      intro u hu
      rcases Finset.mem_erase.mp hu with ⟨hne, hur⟩
      refine Finset.mem_inter.mpr ⟨hall u hur (fun hc => hne (Idx.ext (mem_rowSet.mp hur) hc)), hur⟩
    rw [Finset.Subset.antisymm hsub hsup, Finset.card_erase_of_mem heM_row,
      card_rowSet hi1 hip]

/-- For every `i ∈ Γ(I₀)` satisfying `(P1)`, `(i, α_i(I₀)) ∉ I₀`. -/
private theorem alphaVal_not_mem_of_gamma {p q : ℕ} (hq : 1 ≤ q) {I₀ : Finset (Idx p q)}
    {i : ℕ} (hi1 : 1 ≤ i) (hip : i ≤ p) (hP1 : (I₀ ∩ rowSet p q i).card ≤ qBound q i - 1)
    (hgam : i ∈ gammaSet p q I₀) :
    idxMem p q I₀ i (alphaVal p q I₀ i) = false := by
  rcases (mem_gammaSet.mp hgam).2.2 with rfl | ⟨hi2, hinc⟩
  · have hqb : qBound q 1 = 1 := by unfold qBound; omega
    rw [hqb] at hP1
    have h0 : (I₀ ∩ rowSet p q 1).card = 0 := by omega
    rw [Finset.card_eq_zero] at h0
    by_contra htrue
    simp only [Bool.not_eq_false] at htrue
    rcases idxMem_spec.mp htrue with ⟨hcond, hm⟩
    have hin : (⟨1, alphaVal p q I₀ 1, hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2.1,
        hcond.2.2.2.2⟩ : Idx p q) ∈ I₀ ∩ rowSet p q 1 :=
      Finset.mem_inter.mpr ⟨hm, mem_rowSet.mpr rfl⟩
    rw [h0] at hin
    exact Finset.notMem_empty _ hin
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hi2
    have hsk : i = k + 2 := hk
    have hs1 : i - 1 = k + 1 := by omega
    have hstep : alphaVal p q I₀ (k + 2) = alphaVal p q I₀ (k + 1) + 1 := by
      rw [← hsk, ← hs1]; exact hinc
    dsimp only [alphaVal] at hstep
    split_ifs at hstep with hcond
    · omega
    · simp only [not_or, Bool.not_eq_true] at hcond
      rw [hinc, hs1, hsk]
      exact hcond.2

/-- Inserting `(s, α_s)` (`μ_s < α_s`) into `I₀` preserves `muVal` in EVERY row. -/
theorem muVal_insert_alpha_eq {p q : ℕ} (hq : 1 ≤ q) {I₀ : Finset (Idx p q)}
    {s : ℕ} (hs1 : 1 ≤ s) (hsp : s ≤ p) (hP1 : (I₀ ∩ rowSet p q s).card ≤ qBound q s - 1)
    (hlt : muVal p q I₀ s < alphaVal p q I₀ s)
    (eS : Idx p q) (hsrow : eS.row = s) (hscol : eS.col = alphaVal p q I₀ s) :
    ∀ i, muVal p q (insert eS I₀) i = muVal p q I₀ i := by
  intro i
  by_cases hi : i = s
  · rcases hi with rfl
    have hms := muVal_spec hq hs1 hsp hP1
    let colsOld := (Finset.Icc 1 (qBound q i)).filter fun j => !idxMem p q I₀ i j
    let colsNew := (Finset.Icc 1 (qBound q i)).filter fun j => !idxMem p q (insert eS I₀) i j
    have hm_new : muVal p q I₀ i ∈ colsNew := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hms.2.1, hms.2.2.1⟩, ?_⟩
      simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq]
      intro hmem
      rcases idxMem_spec.mp hmem with ⟨hcond, hm⟩
      rw [Finset.mem_insert] at hm
      rcases hm with heq | hm_old
      · have hc := congrArg Idx.col heq
        simp only [hscol] at hc
        omega
      · have := idxMem_eq_true_iff.mpr hm_old
        dsimp at this
        rw [hms.2.2.2.1] at this
        cases this
    have hneNew : colsNew.Nonempty := ⟨muVal p q I₀ i, hm_new⟩
    have hmu_new : muVal p q (insert eS I₀) i = colsNew.min' hneNew := by
      change (if h : colsNew.Nonempty then colsNew.min' h else qBound q i + 1) = colsNew.min' hneNew
      split_ifs; rfl
    have hneOld : colsOld.Nonempty := hms.1
    have hmu_old : muVal p q I₀ i = colsOld.min' hneOld := by
      change (if h : colsOld.Nonempty then colsOld.min' h else qBound q i + 1) = colsOld.min' hneOld
      split_ifs; rfl
    have hle1 : muVal p q (insert eS I₀) i ≤ muVal p q I₀ i := by
      rw [hmu_new]
      exact Finset.min'_le colsNew _ hm_new
    have hle2 : muVal p q I₀ i ≤ muVal p q (insert eS I₀) i := by
      have hm_new_mem : muVal p q (insert eS I₀) i ∈ colsNew := by
        rw [hmu_new]
        exact Finset.min'_mem colsNew hneNew
      rcases Finset.mem_filter.mp hm_new_mem with ⟨hIcc, hnot⟩
      have hm_old_mem : muVal p q (insert eS I₀) i ∈ colsOld := by
        refine Finset.mem_filter.mpr ⟨hIcc, ?_⟩
        simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq] at hnot ⊢
        intro hm_old
        apply hnot
        rcases idxMem_spec.mp hm_old with ⟨hcond, hm⟩
        exact idxMem_spec.mpr ⟨hcond, Finset.mem_insert_of_mem hm⟩
      rw [hmu_old]
      exact Finset.min'_le colsOld _ hm_old_mem
    omega
  · unfold muVal
    have heq_cols : (Finset.Icc 1 (qBound q i)).filter (fun j => !idxMem p q (insert eS I₀) i j) =
        (Finset.Icc 1 (qBound q i)).filter (fun j => !idxMem p q I₀ i j) := by
      ext j
      simp only [Finset.mem_filter, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, idxMem_spec]
      refine and_congr_right fun _ => not_congr ⟨?_, ?_⟩
      · rintro ⟨hcond, hm⟩
        rcases Finset.mem_insert.mp hm with heq | hm_old
        · have hr := congrArg Idx.row heq; simp [hsrow] at hr; exact False.elim (hi hr)
        · exact ⟨hcond, hm_old⟩
      · rintro ⟨hcond, hm_old⟩
        exact ⟨hcond, Finset.mem_insert_of_mem hm_old⟩
    simp only [heq_cols]

/-- First row `k₀ ≤ i` outside `Γ(I₀)` when `α_i < q(i)` and `1 ≤ i ≤ p`. -/
private def firstNonGamma (p q : ℕ) (I₀ : Finset (Idx p q)) (i : ℕ) : ℕ :=
  let s := (Finset.Icc 1 i).filter fun k => k ∉ gammaSet p q I₀
  if h : s.Nonempty then s.min' h else i + 1

private theorem firstNonGamma_spec {p q : ℕ} (_hq : 1 ≤ q) {I₀ : Finset (Idx p q)} {i : ℕ}
    (hi1 : 1 ≤ i) (hip : i ≤ p) (hlt : alphaVal p q I₀ i < qBound q i) :
    let k0 := firstNonGamma p q I₀ i
    2 ≤ k0 ∧ k0 ≤ i ∧ k0 ∉ gammaSet p q I₀ ∧
    (∀ r, 1 ≤ r → r < k0 → r ∈ gammaSet p q I₀) ∧
    alphaVal p q I₀ k0 + 1 = k0 := by
  let s := (Finset.Icc 1 i).filter fun k => k ∉ gammaSet p q I₀
  have hne : s.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ k, 1 ≤ k → k ≤ i → k ∈ gammaSet p q I₀ := by
      intro k hk1 hki
      by_contra hnot
      have hmem : k ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hki⟩, hnot⟩
      rw [hemp] at hmem
      exact Finset.notMem_empty k hmem
    have hEq : ∀ k, 1 ≤ k → k ≤ i → alphaVal p q I₀ k = k := by
      intro k hk1 hki
      induction k with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero => rfl
        | succ r =>
          have ih' := ih (by omega) (by omega)
          rcases (mem_gammaSet.mp (hall (r + 2) (by omega) hki)).2.2 with h1 | ⟨_, hinc⟩
          · omega
          · rw [hinc, show r + 2 - 1 = r + 1 from rfl, ih']
    have halpha_eq := hEq i hi1 le_rfl
    have hqb_le : qBound q i ≤ i := Nat.min_le_left i q
    omega
  have hk0_mem : firstNonGamma p q I₀ i ∈ s := by
    dsimp only [firstNonGamma]
    split_ifs with hc
    · exact Finset.min'_mem _ _
    · exact False.elim (hc hne)
  rcases Finset.mem_filter.mp hk0_mem with ⟨hIcc, hk0_not⟩
  rcases Finset.mem_Icc.mp hIcc with ⟨hk0_1, hk0_i⟩
  have h1_in : 1 ∈ gammaSet p q I₀ :=
    mem_gammaSet.mpr ⟨le_rfl, le_trans hi1 hip, Or.inl rfl⟩
  have hk0_2 : 2 ≤ firstNonGamma p q I₀ i := by
    rcases eq_or_lt_of_le hk0_1 with heq | hlt1
    · exfalso; rw [← heq] at hk0_not; exact hk0_not h1_in
    · exact hlt1
  have hpref : ∀ r, 1 ≤ r → r < firstNonGamma p q I₀ i → r ∈ gammaSet p q I₀ := by
    intro r hr1 hrlt
    by_contra hnot
    have hrmem : r ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr1, by omega⟩, hnot⟩
    have hle : firstNonGamma p q I₀ i ≤ r := by
      dsimp only [firstNonGamma]
      split_ifs with hc
      · exact Finset.min'_le _ r hrmem
      · exact False.elim (hc hne)
    omega
  have hEq_pref : ∀ r, 1 ≤ r → r < firstNonGamma p q I₀ i → alphaVal p q I₀ r = r := by
    intro r hr1 hrlt
    induction r with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => rfl
      | succ t =>
        have ih' := ih (by omega) (by omega)
        rcases (mem_gammaSet.mp (hpref (t + 2) (by omega) hrlt)).2.2 with h1 | ⟨_, hinc⟩
        · omega
        · rw [hinc, show t + 2 - 1 = t + 1 from rfl, ih']
  have hpred : alphaVal p q I₀ (firstNonGamma p q I₀ i) =
      alphaVal p q I₀ (firstNonGamma p q I₀ i - 1) :=
    alphaVal_eq_pred_of_not_mem_gamma hk0_2 (le_trans hk0_i hip) hk0_not
  have hpred_val := hEq_pref (firstNonGamma p q I₀ i - 1) (by omega) (by omega)
  exact ⟨hk0_2, hk0_i, hk0_not, hpref, by omega⟩

/-- **Explicit `GridPath` for Remark 4 (`alphaShiftPath`):** Given `1 ≤ i ≤ p` and
`α_i(I₀) < q(i)`, constructs the path `r ↦ (r, α_r(I₀) + 1)` starting on the main diagonal
`(k₀, k₀)` (`k₀ = firstNonGamma p q I₀ i`) and ending at `(i, α_i(I₀) + 1)`. -/
def alphaShiftPath {p q : ℕ} (hq : 1 ≤ q) (I₀ : Finset (Idx p q)) (i : ℕ)
    (hi1 : 1 ≤ i) (hip : i ≤ p) (hlt : alphaVal p q I₀ i < qBound q i) : GridPath p q where
  startRow := firstNonGamma p q I₀ i
  endRow := i
  start_le_end := (firstNonGamma_spec hq hi1 hip hlt).2.1
  end_le_p := hip
  col r _ _ := alphaVal p q I₀ r + 1
  col_le_row r h1 h2 := by
    have hsp := firstNonGamma_spec hq hi1 hip hlt
    have hk0 := hsp.2.2.2.2
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h1
    induction d with
    | zero => simp only [Nat.add_zero]; omega
    | succ t ih =>
      have ih' := ih (Nat.le_add_right _ t) (by omega)
      change alphaVal p q I₀ (firstNonGamma p q I₀ i + (t + 1)) + 1 ≤
        firstNonGamma p q I₀ i + (t + 1)
      have hstep := alphaVal_step p q I₀ (i := firstNonGamma p q I₀ i + t) (by have := hsp.1; omega)
      rw [Nat.add_assoc] at hstep
      rcases hstep with heq | hinc <;> omega
  col_le_q r h1 h2 := by
    have hmono := alphaVal_mono p q I₀ (by have := (firstNonGamma_spec hq hi1 hip hlt).1; omega) h2
    have hqb : qBound q i ≤ q := Nat.min_le_right i q
    omega
  step r h1 h2 := by
    have hsp := firstNonGamma_spec hq hi1 hip hlt
    rcases alphaVal_step p q I₀ (i := r) (by have := hsp.1; omega) with h | h <;> simp [h]

/-- `alphaShiftPath` starts on the main diagonal `startNode.row = startNode.col` with `1 ≤ col`. -/
theorem alphaShiftPath_startNode {p q : ℕ} (hq : 1 ≤ q) (I₀ : Finset (Idx p q)) (i : ℕ)
    (hi1 : 1 ≤ i) (hip : i ≤ p) (hlt : alphaVal p q I₀ i < qBound q i) :
    (alphaShiftPath hq I₀ i hi1 hip hlt).startNode.row =
      (alphaShiftPath hq I₀ i hi1 hip hlt).startNode.col ∧
    1 ≤ (alphaShiftPath hq I₀ i hi1 hip hlt).startNode.col := by
  have hsp := firstNonGamma_spec hq hi1 hip hlt
  simp only [alphaShiftPath, GridPath.startNode]
  exact ⟨hsp.2.2.2.2.symm, by omega⟩

/-- `alphaShiftPath` ends at `(i, α_i(I₀) + 1)`. -/
theorem alphaShiftPath_endNode {p q : ℕ} (hq : 1 ≤ q) (I₀ : Finset (Idx p q)) (i : ℕ)
    (hi1 : 1 ≤ i) (hip : i ≤ p) (hlt : alphaVal p q I₀ i < qBound q i) :
    (alphaShiftPath hq I₀ i hi1 hip hlt).endNode.row = i ∧
    (alphaShiftPath hq I₀ i hi1 hip hlt).endNode.col = alphaVal p q I₀ i + 1 :=
  ⟨rfl, rfl⟩

/-- `alphaShiftPath.sIdxSet` equals `shiftedColSet p q I₀ i` verbatim. -/
theorem alphaShiftPath_sIdxSet {p q : ℕ} (hq : 1 ≤ q) (I₀ : Finset (Idx p q)) (i : ℕ)
    (hi1 : 1 ≤ i) (hip : i ≤ p) (hlt : alphaVal p q I₀ i < qBound q i) :
    (alphaShiftPath hq I₀ i hi1 hip hlt).sIdxSet = shiftedColSet p q I₀ i := by
  have hsp := firstNonGamma_spec hq hi1 hip hlt
  ext e
  rw [GridPath.sIdxSet, Finset.mem_filter, GridPath.sSet, Finset.mem_filter,
    shiftedColSet, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, Idx.toGridNode, alphaShiftPath]
  constructor
  · rintro ⟨h1, h2, hcol, hstart | ⟨hprev, hprev_eq⟩⟩
    · refine ⟨h2, ?_, hcol⟩
      rw [hstart]; exact hsp.2.2.1
    · refine ⟨h2, fun hgam => ?_, hcol⟩
      rcases (mem_gammaSet.mp hgam).2.2 with heq1 | ⟨_, hinc⟩
      · omega
      · omega
  · rintro ⟨hle_i, hnot_gam, hcol⟩
    have hge_k0 : firstNonGamma p q I₀ i ≤ e.row := by
      by_contra hlt_k0
      exact hnot_gam (hsp.2.2.2.1 e.row e.row_pos (by omega))
    refine ⟨hge_k0, hle_i, hcol, ?_⟩
    by_cases heq_k0 : e.row = firstNonGamma p q I₀ i
    · exact Or.inl heq_k0
    · refine Or.inr ⟨by omega, ?_⟩
      have heq_pred := alphaVal_eq_pred_of_not_mem_gamma (by omega) e.row_le hnot_gam
      omega

/-- **Remark 4 (Kaibel–Peinhardt–Pfetsch 2011, p. 8):** For every `i ∈ [p]` with `α_i(I₀) < q(i)`,
`S_i(I₀) ⊆ I₀`; furthermore, for any `e ∈ I_{p,q}` with `e.row ≥ 2` and either
`(e.row ∈ Γ ∧ e.col = α_{e.row} + 1)` or `(e.row ∉ Γ ∧ e.col = α_{e.row} + 2)`,
`S_{e.row - 1}(I₀)` is a valid shifted column for `e` contained in `I₀`. -/
theorem remark4_shiftedCol {p q : ℕ} (hq : 1 ≤ q) (I₀ : Finset (Idx p q)) :
    (∀ i, 1 ≤ i → i ≤ p → alphaVal p q I₀ i < qBound q i →
      shiftedColSet p q I₀ i ⊆ I₀) ∧
    (∀ e : Idx p q, 2 ≤ e.row →
      ((e.row ∈ gammaSet p q I₀ ∧ e.col = alphaVal p q I₀ e.row + 1) ∨
       (e.row ∉ gammaSet p q I₀ ∧ e.col = alphaVal p q I₀ e.row + 2)) →
      IsShiftedColumnFor e (shiftedColSet p q I₀ (e.row - 1)) ∧
      shiftedColSet p q I₀ (e.row - 1) ⊆ I₀) := by
  have hsub : ∀ i, 1 ≤ i → i ≤ p → alphaVal p q I₀ i < qBound q i →
      shiftedColSet p q I₀ i ⊆ I₀ := by
    intro i hi1 hip hlt e he
    simp only [shiftedColSet, Finset.mem_filter, Finset.mem_univ, true_and] at he
    have he2 : 2 ≤ e.row := by
      by_contra hlt2
      have he1 : e.row = 1 := by have := e.row_pos; omega
      exact he.2.1 (mem_gammaSet.mpr ⟨e.row_pos, e.row_le, Or.inl he1⟩)
    have hlt_e : alphaVal p q I₀ e.row < qBound q e.row := by
      have hmono := alphaVal_mono p q I₀ e.row_pos he.1
      have hq_e : alphaVal p q I₀ e.row < q := lt_of_le_of_lt hmono (lt_of_lt_of_le hlt (Nat.min_le_right i q))
      have hrow_e : alphaVal p q I₀ e.row < e.row := by
        have hpred := alphaVal_eq_pred_of_not_mem_gamma he2 e.row_le he.2.1
        have hprev := alphaVal_le_row p q I₀ hq (i := e.row - 1) (by omega)
        omega
      unfold qBound
      exact lt_min hrow_e hq_e
    have hmem_true := not_mem_gamma_mem_I0 hq he2 e.row_le he.2.1 hlt_e
    have hmem_e : idxMem p q I₀ e.row e.col = true := by rw [he.2.2]; exact hmem_true
    exact idxMem_eq_true_iff.mp hmem_e
  refine ⟨hsub, fun e he2 hcase => ?_⟩
  have hlt_prev : alphaVal p q I₀ (e.row - 1) < qBound q (e.row - 1) := by
    have hrow_lt : alphaVal p q I₀ (e.row - 1) < e.row - 1 ∨
        alphaVal p q I₀ (e.row - 1) = e.row - 1 :=
      lt_or_eq_of_le (alphaVal_le_row p q I₀ hq (i := e.row - 1) (by omega))
    rcases hcase with ⟨hgam, hcol⟩ | ⟨hnot, hcol⟩
    · rcases (mem_gammaSet.mp hgam).2.2 with heq1 | ⟨_, hinc⟩
      · omega
      · have h1 : alphaVal p q I₀ (e.row - 1) + 1 ≤ q := by
          have := e.col_le_q; omega
        have h2 : alphaVal p q I₀ (e.row - 1) + 1 ≤ e.row - 1 ∨
            alphaVal p q I₀ (e.row - 1) = e.row - 1 := by omega
        -- Wait: if `α_{r-1} = r - 1` and `e.row ∈ Γ`, then `e.col = α_r + 1 = r + 1 > r = e.row`,
        -- impossible for `e : Idx p q` (`e.col ≤ e.row`)!
        have hcol_le := e.col_le_row
        unfold qBound
        omega
    · have hpred := alphaVal_eq_pred_of_not_mem_gamma he2 e.row_le hnot
      have hcol_le := e.col_le_row
      have hcol_q := e.col_le_q
      unfold qBound
      omega
  have he2_col : 2 ≤ e.col := by
    rcases hcase with ⟨_, hcol⟩ | ⟨_, hcol⟩
    · have := alphaVal_pos p q I₀ e.row_pos; omega
    · have := alphaVal_pos p q I₀ e.row_pos; omega
  have he_pos := e.row_pos
  have he_le := e.row_le
  have hc_pos := e.col_pos
  have hc_row := e.col_le_row
  have hc_q := e.col_le_q
  let Γ := alphaShiftPath hq I₀ (e.row - 1) (by omega) (by omega) hlt_prev
  have hst := alphaShiftPath_startNode hq I₀ (e.row - 1) (by omega) (by omega) hlt_prev
  have hed := alphaShiftPath_endNode hq I₀ (e.row - 1) (by omega) (by omega) hlt_prev
  have hend_eq : Γ.endNode = e.diagTail := by
    ext
    · exact hed.1
    · rw [hed.2]
      rcases hcase with ⟨hgam, hcol⟩ | ⟨hnot, hcol⟩
      · rcases (mem_gammaSet.mp hgam).2.2 with heq1 | ⟨_, hinc⟩
        · omega
        · simp only [Idx.diagTail]; omega
      · have hpred := alphaVal_eq_pred_of_not_mem_gamma he2 e.row_le hnot
        simp only [Idx.diagTail]; omega
  refine ⟨⟨he2_col, Γ, hst.1, hst.2, hend_eq,
      alphaShiftPath_sIdxSet hq I₀ (e.row - 1) (by omega) (by omega) hlt_prev⟩,
    hsub (e.row - 1) (by omega) (by omega) hlt_prev⟩

/-- **Lemma 2 (Kaibel–Peinhardt–Pfetsch 2011, p. 8–9):** No vertex `x ∈ O^{=}_{p,q} ∩ F` has its
`1`-entry in row `i` in a column `j > α_i(I₀)`. -/
theorem lemma2_no_one_gt_alpha {p q : ℕ} (hpq : q ≤ p) (hq : 1 ≤ q) {I₀ : Finset (Idx p q)}
    {x : Idx p q → ℚ} (hx : IsPartitioningMatrix p q x) (hzero : ∀ u ∈ I₀, x u = 0)
    {e : Idx p q} (hgt : alphaVal p q I₀ e.row < e.col) : x e = 0 := by
  have hxQ : InQEq p q x := by
    have hxMem : x ∈ PartitioningOrbitope p q := subset_convexHull ℚ _ hx
    rw [theorem11_partitioning_eq_QEq hpq] at hxMem
    exact hxMem
  have hnonneg : ∀ u : Idx p q, 0 ≤ x u := hxQ.1.1
  by_cases hgam : e.row ∈ gammaSet p q I₀
  · have he2 : 2 ≤ e.row := by
      by_contra hlt2
      have h1 : e.row = 1 := by have := e.row_pos; omega
      have ha1 : alphaVal p q I₀ 1 = 1 := rfl
      have hcr := e.col_le_row
      rw [h1, ha1] at hgt
      omega
    let eBar : Idx p q := ⟨e.row, alphaVal p q I₀ e.row + 1, e.row_pos, e.row_le, by omega,
      by have := e.col_le_row; omega, le_trans (by omega : alphaVal p q I₀ e.row + 1 ≤ e.col) e.col_le_q⟩
    obtain ⟨hsci, hsub⟩ := (remark4_shiftedCol hq I₀).2 eBar he2 (Or.inl ⟨hgam, rfl⟩)
    have hineq := hxQ.1.2.2 eBar (shiftedColSet p q I₀ (eBar.row - 1)) hsci
    have hS0 : ∑ u ∈ shiftedColSet p q I₀ (eBar.row - 1), x u = 0 :=
      Finset.sum_eq_zero fun u hu => hzero u (hsub hu)
    have hbar0 : ∑ u ∈ barSet p q eBar.row eBar.col, x u = 0 :=
      le_antisymm (by linarith) (Finset.sum_nonneg fun u _ => hnonneg u)
    have he_mem : e ∈ barSet p q eBar.row eBar.col :=
      mem_barSet.mpr ⟨rfl, by dsimp [eBar]; omega⟩
    exact (Finset.sum_eq_zero_iff_of_nonneg fun u _ => hnonneg u).mp hbar0 e he_mem
  · have he2 : 2 ≤ e.row := by
      by_contra hlt2
      have h1 : e.row = 1 := by have := e.row_pos; omega
      exact hgam (mem_gammaSet.mpr ⟨e.row_pos, e.row_le, Or.inl h1⟩)
    by_cases heq1 : e.col = alphaVal p q I₀ e.row + 1
    · have hnot_mem := not_mem_gamma_mem_I0 hq he2 e.row_le hgam
        (by unfold qBound; have := e.col_le_row; have := e.col_le_q; omega)
      have he_in : e ∈ I₀ := idxMem_eq_true_iff.mp (by rw [heq1]; exact hnot_mem)
      exact hzero e he_in
    · have hge2 : alphaVal p q I₀ e.row + 2 ≤ e.col := by omega
      let eBar : Idx p q := ⟨e.row, alphaVal p q I₀ e.row + 2, e.row_pos, e.row_le, by omega,
        by have := e.col_le_row; omega, le_trans hge2 e.col_le_q⟩
      obtain ⟨hsci, hsub⟩ := (remark4_shiftedCol hq I₀).2 eBar he2 (Or.inr ⟨hgam, rfl⟩)
      have hineq := hxQ.1.2.2 eBar (shiftedColSet p q I₀ (eBar.row - 1)) hsci
      have hS0 : ∑ u ∈ shiftedColSet p q I₀ (eBar.row - 1), x u = 0 :=
        Finset.sum_eq_zero fun u hu => hzero u (hsub hu)
      have hbar0 : ∑ u ∈ barSet p q eBar.row eBar.col, x u = 0 :=
        le_antisymm (by linarith) (Finset.sum_nonneg fun u _ => hnonneg u)
      have he_mem : e ∈ barSet p q eBar.row eBar.col :=
        mem_barSet.mpr ⟨rfl, by dsimp [eBar]; exact hge2⟩
      exact (Finset.sum_eq_zero_iff_of_nonneg fun u _ => hnonneg u).mp hbar0 e he_mem

/-- Witness `0/1`-point `x⋆(I₀)` of `Lemma 3` (Kaibel–Peinhardt–Pfetsch 2011, p. 9):
in row `i ∈ Γ(I₀)` puts its `1` at `(i, α_i(I₀))`, and in row `i ∉ Γ(I₀)` puts its `1` at
`(i, μ_i(I₀))`. -/
def witnessXStar (p q : ℕ) (I₀ : Finset (Idx p q)) (e : Idx p q) : ℚ :=
  if e.row ∈ gammaSet p q I₀ then
    if e.col = alphaVal p q I₀ e.row then 1 else 0
  else
    if e.col = muVal p q I₀ e.row then 1 else 0

/-- Helper: given `1 ≤ t ≤ α_r` and `r ≤ p`, there is `s ≤ r` with `s ∈ Γ(I₀)` and `α_s = t`. -/
private theorem exists_gamma_alpha_eq {p q : ℕ} {I₀ : Finset (Idx p q)}
    {r t : ℕ} (hr1 : 1 ≤ r) (hrp : r ≤ p) (ht1 : 1 ≤ t) (htr : t ≤ alphaVal p q I₀ r) :
    ∃ s, 1 ≤ s ∧ s ≤ r ∧ s ∈ gammaSet p q I₀ ∧ alphaVal p q I₀ s = t := by
  have hex : ∀ k, 1 ≤ k → k ≤ p → t ≤ alphaVal p q I₀ k →
      ∃ s, 1 ≤ s ∧ s ≤ k ∧ s ∈ gammaSet p q I₀ ∧ alphaVal p q I₀ s = t := by
    intro k hk1 hkp htk
    induction k with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero =>
        have h1 : alphaVal p q I₀ 1 = 1 := rfl
        rw [h1] at htk
        have ht_eq : t = 1 := by omega
        subst ht_eq
        exact ⟨1, le_rfl, le_rfl, mem_gammaSet.mpr ⟨le_rfl, hkp, Or.inl rfl⟩, rfl⟩
      | succ u =>
        by_cases heq : alphaVal p q I₀ (u + 2) = t
        · by_cases hgam : u + 2 ∈ gammaSet p q I₀
          · exact ⟨u + 2, by omega, le_rfl, hgam, heq⟩
          · have hpred := alphaVal_eq_pred_of_not_mem_gamma (by omega) hkp hgam
            change alphaVal p q I₀ (u + 2) = alphaVal p q I₀ (u + 1) at hpred
            obtain ⟨s, hs1, hsu, hsG, hsa⟩ := ih (by omega) (by omega) (by rw [← hpred]; exact htk)
            exact ⟨s, hs1, by omega, hsG, hsa⟩
        · have hlt : t < alphaVal p q I₀ (u + 2) := lt_of_le_of_ne htk (Ne.symm heq)
          have hst := alphaVal_step p q I₀ (i := u + 1) (by omega)
          rw [show u + 1 + 1 = u + 2 from rfl] at hst
          have htk' : t ≤ alphaVal p q I₀ (u + 1) := by
            rcases hst with h | h
            · exact h ▸ htk
            · rw [h] at hlt; exact Nat.le_of_lt_succ hlt
          obtain ⟨s, hs1, hsu, hsG, hsa⟩ := ih (by omega) (by omega) htk'
          exact ⟨s, hs1, by omega, hsG, hsa⟩
  exact hex r hr1 hrp htr

/-- **Lemma 3 (Kaibel–Peinhardt–Pfetsch 2011, p. 9):** If `μ_i(I₀) ≤ α_i(I₀)` for all `i ∈ [p]`,
then `witnessXStar p q I₀ ∈ O^{=}_{p,q} ∩ F` (`IsPartitioningMatrix` and in `cubeFace I₀ I₁`). -/
theorem witnessXStar_mem {p q : ℕ} (_hpq : q ≤ p) (hq : 1 ≤ q) {I₀ I₁ : Finset (Idx p q)}
    (hvalid : ValidPartFix p q I₀ I₁)
    (hle : ∀ i, 1 ≤ i → i ≤ p → muVal p q I₀ i ≤ alphaVal p q I₀ i) :
    IsPartitioningMatrix p q (witnessXStar p q I₀) ∧
      witnessXStar p q I₀ ∈ cubeFace I₀ I₁ ∧
      witnessXStar p q I₀ ∈ PartitioningOrbitope p q ∩ cubeFace I₀ I₁ := by
  have hbin : ∀ e : Idx p q, witnessXStar p q I₀ e = 0 ∨ witnessXStar p q I₀ e = 1 := by
    intro e; unfold witnessXStar; split_ifs <;> [right; left; right; left] <;> rfl
  have htarget : ∀ i, 1 ≤ i → i ≤ p → ∃ e0 ∈ rowSet p q i,
      e0.col = (if i ∈ gammaSet p q I₀ then alphaVal p q I₀ i else muVal p q I₀ i) ∧
      e0 ∉ I₀ ∧ witnessXStar p q I₀ e0 = 1 ∧
      ∀ e ∈ rowSet p q i, e ≠ e0 → witnessXStar p q I₀ e = 0 := by
    intro i hi1 hip
    by_cases hgam : i ∈ gammaSet p q I₀
    · let e0 : Idx p q := ⟨i, alphaVal p q I₀ i, hi1, hip, alphaVal_pos p q I₀ hi1,
        alphaVal_le_row p q I₀ hq hi1, alphaVal_le_q p q I₀ hq hi1⟩
      have hnot_mem := alphaVal_not_mem_of_gamma hq hi1 hip (hvalid.1 i hi1 hip) hgam
      have he0_not : e0 ∉ I₀ := fun hm => by
        have ht := idxMem_eq_true_iff.mpr hm
        dsimp [e0] at ht; rw [hnot_mem] at ht; cases ht
      refine ⟨e0, mem_rowSet.mpr rfl, by simp [hgam, e0], he0_not, ?_, fun e he hne => ?_⟩
      · simp [witnessXStar, hgam, e0]
      · simp only [witnessXStar, mem_rowSet.mp he, hgam, ↓reduceIte]
        have hcol_ne : e.col ≠ alphaVal p q I₀ i := fun hc =>
          hne (Idx.ext (mem_rowSet.mp he) hc)
        simp [hcol_ne]
    · have hms := muVal_spec hq hi1 hip (hvalid.1 i hi1 hip)
      let e0 : Idx p q := ⟨i, muVal p q I₀ i, hi1, hip, hms.2.1,
        le_trans hms.2.2.1 (Nat.min_le_left i q), le_trans hms.2.2.1 (Nat.min_le_right i q)⟩
      have he0_not : e0 ∉ I₀ := fun hm => by
        have ht := idxMem_eq_true_iff.mpr hm
        dsimp [e0] at ht; rw [hms.2.2.2.1] at ht; cases ht
      refine ⟨e0, mem_rowSet.mpr rfl, by simp [hgam, e0], he0_not, ?_, fun e he hne => ?_⟩
      · simp [witnessXStar, hgam, e0]
      · simp only [witnessXStar, mem_rowSet.mp he, hgam, ↓reduceIte]
        have hcol_ne : e.col ≠ muVal p q I₀ i := fun hc =>
          hne (Idx.ext (mem_rowSet.mp he) hc)
        simp [hcol_ne]
  have hrow_eq : ∀ i, 1 ≤ i → i ≤ p → ∑ e ∈ rowSet p q i, witnessXStar p q I₀ e = 1 := by
    intro i hi1 hip
    obtain ⟨e0, he0mem, _, _, he01, hrest⟩ := htarget i hi1 hip
    rw [← Finset.add_sum_erase _ _ he0mem, he01,
      Finset.sum_eq_zero fun e he => hrest e (Finset.mem_erase.mp he).2 (Finset.mem_erase.mp he).1,
      add_zero]
  have hrow_le : ∀ i, ∑ e ∈ rowSet p q i, witnessXStar p q I₀ e ≤ 1 := by
    intro i
    by_cases hi : 1 ≤ i ∧ i ≤ p
    · exact le_of_eq (hrow_eq i hi.1 hi.2)
    · have hemp : rowSet p q i = ∅ := by
        ext e; simp only [mem_rowSet, Finset.notMem_empty, iff_false]
        intro hr; exact hi ⟨hr ▸ e.row_pos, hr ▸ e.row_le⟩
      simp [hemp]
  have hprev : ∀ e : Idx p q, 2 ≤ e.col → witnessXStar p q I₀ e = 1 →
      ∃ e' : Idx p q, e'.col = e.col - 1 ∧ e'.row < e.row ∧ witnessXStar p q I₀ e' = 1 := by
    intro e hc2 he1
    have hle_alpha : e.col ≤ alphaVal p q I₀ e.row := by
      unfold witnessXStar at he1
      split_ifs at he1 with hgam hc
      · exact le_of_eq hc
      · norm_num at he1
      · have := hle e.row e.row_pos e.row_le; omega
      · norm_num at he1
    have hrow2 : 2 ≤ e.row := le_trans hc2 e.col_le_row
    have her_le := e.row_le
    have hec_le := e.col_le_row
    have heq_le := e.col_le_q
    have hle_pred : e.col - 1 ≤ alphaVal p q I₀ (e.row - 1) := by
      have hst := alphaVal_step p q I₀ (i := e.row - 1) (by omega)
      have hidx : e.row - 1 + 1 = e.row := by omega
      rw [hidx] at hst
      rcases hst with heq | hinc <;> omega
    obtain ⟨s, hs1, hsr, hsG, hsa⟩ :=
      exists_gamma_alpha_eq (by omega) (by omega : e.row - 1 ≤ p) (by omega) hle_pred
    let e' : Idx p q := ⟨s, e.col - 1, hs1, by omega, by omega,
      by rw [← hsa]; exact alphaVal_le_row p q I₀ hq hs1, by omega⟩
    refine ⟨e', rfl, by dsimp [e']; omega, ?_⟩
    simp [witnessXStar, hsG, e', hsa]
  have hpart : IsPartitioningMatrix p q (witnessXStar p q I₀) :=
    ⟨(isPackingMatrix_iff_prevCol (witnessXStar p q I₀)).mpr ⟨hbin, hrow_le, hprev⟩, hrow_eq⟩
  have hzero : ∀ e ∈ I₀, witnessXStar p q I₀ e = 0 := by
    intro e he0
    obtain ⟨e0, he0mem, _, he0not, _, hrest⟩ := htarget e.row e.row_pos e.row_le
    have hne : e ≠ e0 := fun heq => he0not (heq ▸ he0)
    exact hrest e (mem_rowSet.mpr rfl) hne
  have hF := isPartitioningMatrix_mem_cubeFace hvalid.2 hpart hzero
  exact ⟨hpart, hF, subset_convexHull ℚ _ hpart, hF⟩

/-- Helper: moving the `1` in row `i ∉ Γ(I₀)` of `witnessXStar` from `(i, μ_i)` to `(i, j)`
(`(i, j) ∉ I₀`, `j ≤ α_i`) produces a valid point in `O^{=}_{p,q} ∩ F`. -/
private theorem witnessXStar_move_row_mem {p q : ℕ} (hpq : q ≤ p) (hq : 1 ≤ q)
    {I₀ I₁ : Finset (Idx p q)} (hvalid : ValidPartFix p q I₀ I₁)
    (hle : ∀ r, 1 ≤ r → r ≤ p → muVal p q I₀ r ≤ alphaVal p q I₀ r)
    {e : Idx p q} (hnot_gam : e.row ∉ gammaSet p q I₀) (he_not : e ∉ I₀)
    (hle_a : e.col ≤ alphaVal p q I₀ e.row) :
    let x' := fun u : Idx p q => if u.row = e.row then (if u = e then 1 else 0) else witnessXStar p q I₀ u
    IsPartitioningMatrix p q x' ∧ x' ∈ cubeFace I₀ I₁ ∧
      x' ∈ PartitioningOrbitope p q ∩ cubeFace I₀ I₁ := by
  intro x'
  have hx := (witnessXStar_mem hpq hq hvalid hle).1
  have hbin : ∀ u : Idx p q, x' u = 0 ∨ x' u = 1 := by
    intro u; dsimp only [x']; split_ifs
    · right; rfl
    · left; rfl
    · exact hx.1.1 u
  have hrow_eq : ∀ i, 1 ≤ i → i ≤ p → ∑ u ∈ rowSet p q i, x' u = 1 := by
    intro i hi1 hip
    by_cases hi : i = e.row
    · subst hi
      have he_mem : e ∈ rowSet p q e.row := mem_rowSet.mpr rfl
      rw [← Finset.add_sum_erase _ _ he_mem]
      have hx_e : x' e = 1 := by simp [x']
      have hrest : ∑ u ∈ (rowSet p q e.row).erase e, x' u = 0 := by
        refine Finset.sum_eq_zero fun u hu => ?_
        rw [Finset.mem_erase] at hu
        simp [x', mem_rowSet.mp hu.2, hu.1]
      linarith
    · rw [← hx.2 i hi1 hip]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hur : u.row ≠ e.row := by rw [mem_rowSet.mp hu]; exact hi
      simp [x', hur]
  have hrow_le : ∀ i, ∑ u ∈ rowSet p q i, x' u ≤ 1 := by
    intro i
    by_cases hi : 1 ≤ i ∧ i ≤ p
    · exact le_of_eq (hrow_eq i hi.1 hi.2)
    · have hemp : rowSet p q i = ∅ := by
        ext u; simp only [mem_rowSet, Finset.notMem_empty, iff_false]
        intro hr; exact hi ⟨hr ▸ u.row_pos, hr ▸ u.row_le⟩
      simp [hemp]
  have hprev : ∀ u : Idx p q, 2 ≤ u.col → x' u = 1 →
      ∃ u' : Idx p q, u'.col = u.col - 1 ∧ u'.row < u.row ∧ x' u' = 1 := by
    intro u hc2 hu1
    by_cases hu_row : u.row = e.row
    · have hu_eq : u = e := by
        by_contra hne
        simp only [x', hu_row, ↓reduceIte, hne] at hu1
        norm_num at hu1
      rw [hu_eq] at hc2 ⊢
      have he2 : 2 ≤ e.row := le_trans hc2 e.col_le_row
      have hpred_eq := alphaVal_eq_pred_of_not_mem_gamma he2 e.row_le hnot_gam
      have he_r := e.row_pos
      have he_p := e.row_le
      have he_cr := e.col_le_row
      have he_cq := e.col_le_q
      obtain ⟨s, hs1, hsr, hsG, hsa⟩ :=
        exists_gamma_alpha_eq (by omega) (by omega : e.row - 1 ≤ p) (by omega)
          (by omega : e.col - 1 ≤ alphaVal p q I₀ (e.row - 1))
      let u' : Idx p q := ⟨s, e.col - 1, hs1, by omega, by omega,
        by rw [← hsa]; exact alphaVal_le_row p q I₀ hq hs1, by omega⟩
      have hu'_row : u'.row ≠ e.row := by dsimp [u']; omega
      refine ⟨u', rfl, by dsimp [u']; omega, ?_⟩
      simp [x', hu'_row, witnessXStar, hsG, hsa, u']
    · simp only [x', hu_row, ↓reduceIte] at hu1
      obtain ⟨u', hu'c, hu'r, hu'1⟩ := ((isPackingMatrix_iff_prevCol _).mp hx.1).2.2 u hc2 hu1
      -- Wait: what if `u'` happened to be in `e.row`? Impossible if `u'` was chosen in `Γ`, OR check:
      -- In `witnessXStar`, `e.row ∉ Γ`, wait: `u'` in `isPackingMatrix_iff_prevCol` could be at `e.row`
      -- if `u'` was at `(e.row, μ_{e.row})`!
      -- Instead, just use `exists_gamma_alpha_eq` directly since `u.row ≠ e.row` has `u.col ≤ α_{u.row}`!
      have hle_a_u : u.col ≤ alphaVal p q I₀ u.row := by
        unfold witnessXStar at hu1
        split_ifs at hu1 with hgam hc
        · exact le_of_eq hc
        · norm_num at hu1
        · have := hle u.row u.row_pos u.row_le; omega
        · norm_num at hu1
      have hu2 : 2 ≤ u.row := le_trans hc2 u.col_le_row
      have hur_le := u.row_le
      have huc_le := u.col_le_row
      have huq_le := u.col_le_q
      have her_pos := e.row_pos
      have hle_pred_u : u.col - 1 ≤ alphaVal p q I₀ (u.row - 1) := by
        have hst := alphaVal_step p q I₀ (i := u.row - 1) (by omega)
        have hidx : u.row - 1 + 1 = u.row := by omega
        rw [hidx] at hst
        rcases hst with h | h <;> omega
      obtain ⟨s, hs1, hsr, hsG, hsa⟩ :=
        exists_gamma_alpha_eq (by omega) (by omega : u.row - 1 ≤ p) (by omega) hle_pred_u
      let u'' : Idx p q := ⟨s, u.col - 1, hs1, by omega, by omega,
        by rw [← hsa]; exact alphaVal_le_row p q I₀ hq hs1, by omega⟩
      have hu''_ne : u''.row ≠ e.row := fun heq => hnot_gam (heq ▸ hsG)
      refine ⟨u'', rfl, by dsimp [u'']; omega, ?_⟩
      simp [x', hu''_ne, witnessXStar, hsG, hsa, u'']
  have hpart : IsPartitioningMatrix p q x' :=
    ⟨(isPackingMatrix_iff_prevCol x').mpr ⟨hbin, hrow_le, hprev⟩, hrow_eq⟩
  have hzero : ∀ u ∈ I₀, x' u = 0 := by
    intro u hu0
    by_cases hu_row : u.row = e.row
    · have hne : u ≠ e := fun heq => he_not (heq ▸ hu0)
      simp [x', hu_row, hne]
    · simp only [x', hu_row, ↓reduceIte]
      have hx_mem := (witnessXStar_mem hpq hq hvalid hle).2.1
      exact hx_mem.2.1 u hu0
  have hF := isPartitioningMatrix_mem_cubeFace hvalid.2 hpart hzero
  exact ⟨hpart, hF, subset_convexHull ℚ _ hpart, hF⟩

/-- **Proposition 1, Part (1) (Kaibel–Peinhardt–Pfetsch 2011, p. 9):** Under `ValidPartFix`,
`O^{=}_{p,q} ∩ F = ∅` if and only if there exists `i ∈ [p]` with `μ_i(I₀) > α_i(I₀)`. -/
theorem prop1_empty_iff {p q : ℕ} (hpq : q ≤ p) (hq : 1 ≤ q) {I₀ I₁ : Finset (Idx p q)}
    (hvalid : ValidPartFix p q I₀ I₁) :
    (PartitioningOrbitope p q ∩ cubeFace I₀ I₁ ∩ binaryPoints (Idx p q) = ∅ ↔
      ∃ i, 1 ≤ i ∧ i ≤ p ∧ alphaVal p q I₀ i < muVal p q I₀ i) ∧
    (FixFace (PartitioningOrbitope p q) (cubeFace I₀ I₁) = ∅ ↔
      ∃ i, 1 ≤ i ∧ i ≤ p ∧ alphaVal p q I₀ i < muVal p q I₀ i) := by
  have h1 : PartitioningOrbitope p q ∩ cubeFace I₀ I₁ ∩ binaryPoints (Idx p q) = ∅ ↔
      ∃ i, 1 ≤ i ∧ i ≤ p ∧ alphaVal p q I₀ i < muVal p q I₀ i := by
    constructor
    · intro hemp
      by_contra hnone
      push Not at hnone
      obtain ⟨_, _, hw_mem⟩ := witnessXStar_mem hpq hq hvalid hnone
      have hw_bin : witnessXStar p q I₀ ∈ binaryPoints (Idx p q) := fun e => by
        unfold witnessXStar; split_ifs <;> [right; left; right; left] <;> rfl
      have hmem : witnessXStar p q I₀ ∈ PartitioningOrbitope p q ∩ cubeFace I₀ I₁ ∩ binaryPoints (Idx p q) :=
        ⟨hw_mem, hw_bin⟩
      rw [hemp] at hmem
      exact hmem
    · rintro ⟨i, hi1, hip, hlt⟩
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨hxP, hxF⟩, hxbin⟩
      have hxPart : IsPartitioningMatrix p q x :=
        (partitioningOrbitope_binary_eq p q).subset ⟨hxP, hxbin⟩
      have hrow := hxPart.2 i hi1 hip
      have hall0 : ∀ e ∈ rowSet p q i, x e = 0 := by
        intro e he
        by_cases hle_a : e.col ≤ alphaVal p q I₀ i
        · have hlt_m : e.col < muVal p q I₀ i := lt_of_le_of_lt hle_a hlt
          have hms := muVal_spec hq hi1 hip (hvalid.1 i hi1 hip)
          have hm_mem := hms.2.2.2.2 e.col e.col_pos hlt_m
          have he_in : e ∈ I₀ := idxMem_eq_true_iff.mp (by rw [mem_rowSet.mp he]; exact hm_mem)
          exact hxF.2.1 e he_in
        · have hgt : alphaVal p q I₀ e.row < e.col := by rw [mem_rowSet.mp he]; omega
          exact lemma2_no_one_gt_alpha hpq hq hxPart hxF.2.1 hgt
      have hsum0 : ∑ e ∈ rowSet p q i, x e = 0 := Finset.sum_eq_zero hall0
      linarith
  exact ⟨h1, fixFace_empty_iff.trans h1⟩

/-- **Proposition 1, Part (2) (Kaibel–Peinhardt–Pfetsch 2011, p. 9):** Under `ValidPartFix` and
`∀ i ∈ [p], μ_i(I₀) ≤ α_i(I₀)`, characterizes `I₀⋆ ∩ row_i` completely via `(2a)`, `(2b)`, `(2c)`. -/
theorem prop1_exact_fix {p q : ℕ} (hpq : q ≤ p) (hq : 1 ≤ q) {I₀ I₁ : Finset (Idx p q)}
    (hvalid : ValidPartFix p q I₀ I₁)
    (hle : ∀ i, 1 ≤ i → i ≤ p → muVal p q I₀ i ≤ alphaVal p q I₀ i) :
    let I₀Star := fixZero (PartitioningOrbitope p q) (cubeFace I₀ I₁)
    (∀ i, 1 ≤ i → i ≤ p → i ∉ gammaSet p q I₀ →
      ∀ e ∈ rowSet p q i, e ∈ I₀Star ↔ (e ∈ I₀ ∨ alphaVal p q I₀ i < e.col)) ∧
    (∀ i, 1 ≤ i → i ≤ p → muVal p q I₀ i = alphaVal p q I₀ i →
      ∀ e ∈ rowSet p q i, e ∈ I₀Star ↔ e.col ≠ alphaVal p q I₀ i) ∧
    (∀ (s : ℕ) (hs1 : 1 ≤ s) (hsp : s ≤ p),
      s ∈ gammaSet p q I₀ → muVal p q I₀ s < alphaVal p q I₀ s →
      let eS : Idx p q := ⟨s, alphaVal p q I₀ s, hs1, hsp,
        alphaVal_pos p q I₀ hs1, alphaVal_le_row p q I₀ hq hs1,
        alphaVal_le_q p q I₀ hq hs1⟩
      let I₀' := insert eS I₀
      ((∃ i, s ≤ i ∧ i ≤ p ∧ alphaVal p q I₀' i < muVal p q I₀ i) →
        ∀ e ∈ rowSet p q s, e ∈ I₀Star ↔ e.col ≠ alphaVal p q I₀ s) ∧
      ((∀ i, s ≤ i → i ≤ p → muVal p q I₀ i ≤ alphaVal p q I₀' i) →
        ∀ e ∈ rowSet p q s, e ∈ I₀Star ↔ (e ∈ I₀ ∨ alphaVal p q I₀ s < e.col))) := by
  intro I₀Star
  have h2a : ∀ i, 1 ≤ i → i ≤ p → i ∉ gammaSet p q I₀ →
      ∀ e ∈ rowSet p q i, e ∈ I₀Star ↔ (e ∈ I₀ ∨ alphaVal p q I₀ i < e.col) := by
    intro i hi1 hip hnot_gam e he
    rw [mem_fixZero]
    have hrow_eq : e.row = i := mem_rowSet.mp he
    constructor
    · intro hfix
      by_contra hnot
      push Not at hnot
      obtain ⟨hpart, hF, hx_mem⟩ :=
        witnessXStar_move_row_mem hpq hq hvalid hle (hrow_eq.symm ▸ hnot_gam) hnot.1
          (hrow_eq.symm ▸ hnot.2)
      have hx_bin : (fun u : Idx p q =>
          if u.row = e.row then (if u = e then 1 else 0) else witnessXStar p q I₀ u) ∈
          binaryPoints (Idx p q) := fun u => hpart.1.1 u
      have h0 := hfix _ ⟨hx_mem, hx_bin⟩
      simp only [↓reduceIte] at h0
      norm_num at h0
    · rintro (he0 | hgt) x hx
      · exact hx.1.2.2.1 e he0
      · have hxPart := (partitioningOrbitope_binary_eq p q).subset ⟨hx.1.1, hx.2⟩
        exact lemma2_no_one_gt_alpha hpq hq hxPart hx.1.2.2.1 (hrow_eq.symm ▸ hgt)
  have h2b : ∀ i, 1 ≤ i → i ≤ p → muVal p q I₀ i = alphaVal p q I₀ i →
      ∀ e ∈ rowSet p q i, e ∈ I₀Star ↔ e.col ≠ alphaVal p q I₀ i := by
    intro i hi1 hip hmu_eq e he
    rw [mem_fixZero]
    have hrow_eq : e.row = i := mem_rowSet.mp he
    constructor
    · intro hfix heq
      obtain ⟨hpart, hF, hx_mem⟩ := witnessXStar_mem hpq hq hvalid hle
      have hx_bin : witnessXStar p q I₀ ∈ binaryPoints (Idx p q) := fun u => hpart.1.1 u
      have hx_e0 := hfix _ ⟨hx_mem, hx_bin⟩
      have he_eq : e.col = alphaVal p q I₀ i := heq
      have hx_val : witnessXStar p q I₀ e = 1 := by
        unfold witnessXStar
        rw [hrow_eq]
        simp only [he_eq, hmu_eq]
        split_ifs <;> rfl
      linarith
    · intro hne x hx
      have hxPart := (partitioningOrbitope_binary_eq p q).subset ⟨hx.1.1, hx.2⟩
      by_cases hlt : e.col < muVal p q I₀ i
      · have hms := muVal_spec hq hi1 hip (hvalid.1 i hi1 hip)
        have he_in : e ∈ I₀ := idxMem_eq_true_iff.mp
          (by rw [hrow_eq]; exact hms.2.2.2.2 e.col e.col_pos hlt)
        exact hx.1.2.2.1 e he_in
      · have hgt : alphaVal p q I₀ e.row < e.col := by rw [hrow_eq]; omega
        exact lemma2_no_one_gt_alpha hpq hq hxPart hx.1.2.2.1 hgt
  refine ⟨h2a, h2b, fun s hs1 hsp hsG hlt => ?_⟩
  intro eS I₀'
  have hs2 : 2 ≤ s := by
    by_contra hlt2
    have hs_eq1 : s = 1 := by omega
    subst hs_eq1
    have h1 : alphaVal p q I₀ 1 = 1 := rfl
    have hms := muVal_spec hq hs1 hsp (hvalid.1 1 hs1 hsp)
    omega
  have hmu_eq := muVal_insert_alpha_eq hq hs1 hsp (hvalid.1 s hs1 hsp) hlt eS rfl rfl
  have hms_s := muVal_spec hq hs1 hsp (hvalid.1 s hs1 hsp)
  have hvalid' : ValidPartFix p q I₀' I₁ := by
    refine ⟨fun i hi1 hip => ?_, fun u hu u' hu' hne => Finset.mem_insert_of_mem (hvalid.2 u hu u' hu' hne)⟩
    by_cases his : i = s
    · rcases his with rfl
      let eM : Idx p q := ⟨i, muVal p q I₀ i, hs1, hsp, hms_s.2.1,
        le_trans hms_s.2.2.1 (Nat.min_le_left i q), le_trans hms_s.2.2.1 (Nat.min_le_right i q)⟩
      have heM_not_old : eM ∉ I₀ := fun hm => by
        have ht := idxMem_eq_true_iff.mpr hm; dsimp [eM] at ht; rw [hms_s.2.2.2.1] at ht; cases ht
      have heM_ne : eM ≠ eS := fun heq => by
        have hc := congrArg Idx.col heq; dsimp [eM, eS] at hc; omega
      have heM_not : eM ∉ I₀' := fun hm => by
        rcases Finset.mem_insert.mp hm with h1 | h2
        · exact heM_ne h1
        · exact heM_not_old h2
      have hsub : I₀' ∩ rowSet p q i ⊆ (rowSet p q i).erase eM := by
        intro u hu
        rcases Finset.mem_inter.mp hu with ⟨hu0, hur⟩
        exact Finset.mem_erase.mpr ⟨fun heq => heM_not (heq ▸ hu0), hur⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (mem_rowSet.mpr rfl : eM ∈ rowSet p q i),
        card_rowSet hs1 hsp] at hcard
      exact hcard
    · have heq : I₀' ∩ rowSet p q i = I₀ ∩ rowSet p q i := by
        ext u
        simp only [I₀', Finset.mem_inter, Finset.mem_insert, mem_rowSet]
        constructor
        · rintro ⟨rfl | hu0, rfl⟩
          · exact False.elim (his rfl)
          · exact ⟨hu0, rfl⟩
        · rintro ⟨hu0, hr⟩
          exact ⟨Or.inr hu0, hr⟩
      rw [heq]; exact hvalid.1 i hi1 hip
  have hIns := alphaVal_insert_alpha hq hs2 hsp hsG
  change (∀ i, i < s → alphaVal p q I₀' i = alphaVal p q I₀ i) ∧
    alphaVal p q I₀' s = alphaVal p q I₀ s - 1 ∧
    s ∉ gammaSet p q I₀' at hIns
  constructor
  · rintro ⟨i, his, hip, hgt_i⟩ e he
    have hemp' : PartitioningOrbitope p q ∩ cubeFace I₀' I₁ ∩ binaryPoints (Idx p q) = ∅ := by
      refine (prop1_empty_iff hpq hq hvalid').1.mpr ⟨i, by omega, hip, ?_⟩
      rw [hmu_eq i]; exact hgt_i
    have he_row : e.row = s := mem_rowSet.mp he
    rw [mem_fixZero]
    constructor
    · intro hfix heq
      obtain ⟨hpart, _, hx_mem⟩ := witnessXStar_mem hpq hq hvalid hle
      have hx_bin : witnessXStar p q I₀ ∈ binaryPoints (Idx p q) := fun u => hpart.1.1 u
      have h0 := hfix _ ⟨hx_mem, hx_bin⟩
      have hx1 : witnessXStar p q I₀ e = 1 := by
        unfold witnessXStar; rw [he_row]; simp [hsG, heq]
      linarith
    · intro hne x hx
      by_cases hxeS : x eS = 0
      · have hx_in' : x ∈ PartitioningOrbitope p q ∩ cubeFace I₀' I₁ ∩ binaryPoints (Idx p q) := by
          refine ⟨⟨hx.1.1, hx.1.2.1, fun u hu => ?_, hx.1.2.2.2⟩, hx.2⟩
          rcases Finset.mem_insert.mp hu with rfl | hu0
          · exact hxeS
          · exact hx.1.2.2.1 u hu0
        rw [hemp'] at hx_in'
        exact False.elim hx_in'
      · have hxeS1 : x eS = 1 := (hx.2 eS).resolve_left hxeS
        have hne_eS : e ≠ eS := fun heq => hne (congrArg Idx.col heq)
        have hxP := (partitioningOrbitope_binary_eq p q).subset ⟨hx.1.1, hx.2⟩
        exact row_unique_one hxP.1.1 hxP.1.2.1 (e₁ := eS) (e₂ := e) he_row.symm hne_eS.symm hxeS1
  · intro hle' e he
    have hle_all : ∀ i, 1 ≤ i → i ≤ p → muVal p q I₀' i ≤ alphaVal p q I₀' i := by
      intro i hi1 hip
      rw [hmu_eq i]
      by_cases his : i < s
      · rw [hIns.1 i his]; exact hle i hi1 hip
      · exact hle' i (by omega) hip
    have he_row : e.row = s := mem_rowSet.mp he
    rw [mem_fixZero]
    constructor
    · intro hfix
      by_cases heq_eS : e = eS
      · exfalso
        obtain ⟨hpart, _, hx_mem⟩ := witnessXStar_mem hpq hq hvalid hle
        have hx_bin : witnessXStar p q I₀ ∈ binaryPoints (Idx p q) := fun u => hpart.1.1 u
        have h0 := hfix _ ⟨hx_mem, hx_bin⟩
        have hc : e.col = alphaVal p q I₀ s := by rw [heq_eS]
        have hx1 : witnessXStar p q I₀ e = 1 := by
          unfold witnessXStar; rw [he_row]; simp [hsG, hc]
        linarith
      · by_contra hnot
        push Not at hnot
        have hlt_s : e.col ≤ alphaVal p q I₀ s - 1 := by
          have hne_col : e.col ≠ alphaVal p q I₀ s := fun hc =>
            heq_eS (Idx.ext he_row hc)
          omega
        have hnot' : e ∉ I₀' := fun hm => by
          rcases Finset.mem_insert.mp hm with h1 | h2
          · exact heq_eS h1
          · exact hnot.1 h2
        have hnot_gam : e.row ∉ gammaSet p q I₀' := by rw [he_row]; exact hIns.2.2
        obtain ⟨hpart', hF', hx_mem'⟩ := witnessXStar_move_row_mem hpq hq hvalid' hle_all
          hnot_gam hnot' (by rw [he_row, hIns.2.1]; exact hlt_s)
        have hF_orig : (fun u : Idx p q => if u.row = e.row then (if u = e then 1 else 0)
            else witnessXStar p q I₀' u) ∈ cubeFace I₀ I₁ :=
          ⟨hF'.1, fun u hu => hF'.2.1 u (Finset.mem_insert_of_mem hu), hF'.2.2⟩
        have hx_bin' : (fun u : Idx p q => if u.row = e.row then (if u = e then 1 else 0)
            else witnessXStar p q I₀' u) ∈ binaryPoints (Idx p q) := fun u => hpart'.1.1 u
        have h0 := hfix _ ⟨⟨hx_mem'.1, hF_orig⟩, hx_bin'⟩
        simp only [↓reduceIte] at h0
        norm_num at h0
    · rintro (he0 | hgt) x hx
      · exact hx.1.2.2.1 e he0
      · have hxPart := (partitioningOrbitope_binary_eq p q).subset ⟨hx.1.1, hx.2⟩
        exact lemma2_no_one_gt_alpha hpq hq hxPart hx.1.2.2.1 (he_row.symm ▸ hgt)

end StructuralResults

/-! ## Section 3: Affine Hull of `O^{=}_{p,q}` and Theorem 3 (`SSCI` vs. `SCI`) -/

section AffineHullAndTheorem3

/-- **Affine hull subspace `aff(O^{=}_{p,q})` (Section 4.2, p. 10–11):**
all vectors `x ∈ ℚ^{I_{p,q}}` satisfying every row-sum equation `∑_{e ∈ row_i} x_e = 1`. -/
def partAffSubspace (p q : ℕ) : Set (Idx p q → ℚ) :=
  {x | ∀ i, 1 ≤ i → i ≤ p → ∑ e ∈ rowSet p q i, x e = 1}

/-- Helper: construct a partitioning matrix in `O^{=}_{p,q}` with a `1` at `e₀` (`2 ≤ e₀.col`),
entries `(t, t)` for `1 ≤ t < e₀.col`, and `(r, 1)` for all other rows `r`. -/
private def basisPartMat {p q : ℕ} (e₀ : Idx p q) (useE0 : Bool) (u : Idx p q) : ℚ :=
  if u.row < e₀.col then
    if u.col = u.row then 1 else 0
  else if u.row = e₀.row ∧ useE0 then
    if u.col = e₀.col then 1 else 0
  else
    if u.col = 1 then 1 else 0

private theorem basisPartMat_isPartitioning {p q : ℕ} (hq : 1 ≤ q) {e₀ : Idx p q}
    (_hc2 : 2 ≤ e₀.col) (useE0 : Bool) : IsPartitioningMatrix p q (basisPartMat e₀ useE0) := by
  have hbin : ∀ u, basisPartMat e₀ useE0 u = 0 ∨ basisPartMat e₀ useE0 u = 1 := by
    intro u; unfold basisPartMat; split_ifs <;> [right; left; right; left; right; left] <;> rfl
  have hrow_eq : ∀ i, 1 ≤ i → i ≤ p → ∑ u ∈ rowSet p q i, basisPartMat e₀ useE0 u = 1 := by
    intro i hi1 hip
    by_cases hlt : i < e₀.col
    · let u0 : Idx p q := ⟨i, i, hi1, hip, hi1, le_rfl, le_trans (le_of_lt hlt) e₀.col_le_q⟩
      have hu0_mem : u0 ∈ rowSet p q i := mem_rowSet.mpr rfl
      rw [← Finset.add_sum_erase _ _ hu0_mem]
      have h1 : basisPartMat e₀ useE0 u0 = 1 := by simp [basisPartMat, u0, hlt]
      have h0 : ∑ u ∈ (rowSet p q i).erase u0, basisPartMat e₀ useE0 u = 0 := by
        refine Finset.sum_eq_zero fun u hu => ?_
        rw [Finset.mem_erase] at hu
        have hur := mem_rowSet.mp hu.2
        have hcne : u.col ≠ i := fun hc => hu.1 (Idx.ext hur hc)
        simp [basisPartMat, hur, hlt, hcne]
      linarith
    · by_cases heq : i = e₀.row ∧ useE0 = true
      · let u0 : Idx p q := ⟨i, e₀.col, hi1, hip, e₀.col_pos,
          by rw [heq.1]; exact e₀.col_le_row, e₀.col_le_q⟩
        have hu0_mem : u0 ∈ rowSet p q i := mem_rowSet.mpr rfl
        rw [← Finset.add_sum_erase _ _ hu0_mem]
        have h1 : basisPartMat e₀ useE0 u0 = 1 := by
          dsimp only [basisPartMat, u0]; split_ifs <;> simp_all
        have h0 : ∑ u ∈ (rowSet p q i).erase u0, basisPartMat e₀ useE0 u = 0 := by
          refine Finset.sum_eq_zero fun u hu => ?_
          rw [Finset.mem_erase] at hu
          have hur := mem_rowSet.mp hu.2
          have hcne : u.col ≠ e₀.col := fun hc => hu.1 (Idx.ext hur hc)
          have hlt_u : ¬ u.row < e₀.col := by rw [hur]; exact hlt
          have heq_u : u.row = e₀.row ∧ useE0 = true := ⟨hur.trans heq.1, heq.2⟩
          dsimp only [basisPartMat]
          (split_ifs; first
            | exact False.elim (hlt_u ‹u.row < e₀.col›)
            | exact False.elim (‹¬ (u.row = e₀.row ∧ useE0 = true)› heq_u)
            | exact False.elim (hcne ‹u.col = e₀.col›)
            | rfl)
        linarith
      · let u0 : Idx p q := ⟨i, 1, hi1, hip, le_rfl, hi1, hq⟩
        have hu0_mem : u0 ∈ rowSet p q i := mem_rowSet.mpr rfl
        rw [← Finset.add_sum_erase _ _ hu0_mem]
        have hnot : ¬ (i = e₀.row ∧ useE0 = true) := heq
        have h1 : basisPartMat e₀ useE0 u0 = 1 := by simp [basisPartMat, u0, hlt, hnot]
        have h0 : ∑ u ∈ (rowSet p q i).erase u0, basisPartMat e₀ useE0 u = 0 := by
          refine Finset.sum_eq_zero fun u hu => ?_
          rw [Finset.mem_erase] at hu
          have hur := mem_rowSet.mp hu.2
          have hcne : u.col ≠ 1 := fun hc => hu.1 (Idx.ext hur hc)
          simp [basisPartMat, hur, hlt, hnot, hcne]
        linarith
  have hrow_le : ∀ i, ∑ u ∈ rowSet p q i, basisPartMat e₀ useE0 u ≤ 1 := by
    intro i
    by_cases hi : 1 ≤ i ∧ i ≤ p
    · exact le_of_eq (hrow_eq i hi.1 hi.2)
    · have hemp : rowSet p q i = ∅ := by
        ext u; simp only [mem_rowSet, Finset.notMem_empty, iff_false]
        intro hr; exact hi ⟨hr ▸ u.row_pos, hr ▸ u.row_le⟩
      simp [hemp]
  have hprev : ∀ u : Idx p q, 2 ≤ u.col → basisPartMat e₀ useE0 u = 1 →
      ∃ u' : Idx p q, u'.col = u.col - 1 ∧ u'.row < u.row ∧ basisPartMat e₀ useE0 u' = 1 := by
    intro u hc2 hu1
    by_cases hlt : u.row < e₀.col
    · have hc_eq : u.col = u.row := by
        unfold basisPartMat at hu1; simp only [hlt, ↓reduceIte] at hu1
        split_ifs at hu1 with h; exact h; norm_num at hu1
      have hu_pos := u.row_pos
      have hu_le := u.row_le
      have huc_row := u.col_le_row
      have huc_q := u.col_le_q
      have hu2 : 2 ≤ u.row := le_trans hc2 huc_row
      let u' : Idx p q := ⟨u.row - 1, u.col - 1, by omega, by omega, by omega, by omega, by omega⟩
      refine ⟨u', rfl, by dsimp [u']; omega, ?_⟩
      simp [basisPartMat, u', show u.row - 1 < e₀.col by omega, hc_eq]
    · have heq : u.row = e₀.row ∧ useE0 = true ∧ u.col = e₀.col := by
        dsimp only [basisPartMat] at hu1
        split_ifs at hu1 <;> first
          | exact False.elim (hlt ‹u.row < e₀.col›)
          | exact ⟨‹u.row = e₀.row ∧ useE0 = true›.1, ‹u.row = e₀.row ∧ useE0 = true›.2,
              ‹u.col = e₀.col›⟩
          | (norm_num at hu1; done)
          | omega
      have he0_r := e₀.col_le_row
      have he0_q := e₀.col_le_q
      let u' : Idx p q := ⟨e₀.col - 1, e₀.col - 1, by omega, le_trans (by omega) e₀.row_le,
        by omega, le_rfl, by omega⟩
      refine ⟨u', by simp [u', heq.2.2], by dsimp [u']; omega, ?_⟩
      have hlt_u' : e₀.col - 1 < e₀.col := by omega
      simp [basisPartMat, u', hlt_u']
  exact ⟨(isPackingMatrix_iff_prevCol _).mpr ⟨hbin, hrow_le, hprev⟩, hrow_eq⟩

private theorem basisPartMat_sub {p q : ℕ} (hq : 1 ≤ q) {e₀ : Idx p q} (hc2 : 2 ≤ e₀.col) :
    let e₁ : Idx p q := ⟨e₀.row, 1, e₀.row_pos, e₀.row_le, le_rfl, e₀.row_pos, hq⟩
    basisPartMat e₀ true - basisPartMat e₀ false =
      Pi.single e₀ (1 : ℚ) - Pi.single e₁ (1 : ℚ) := by
  intro e₁
  ext u
  simp only [Pi.sub_apply, Pi.single_apply]
  have hnot_lt : ¬ (e₀.row < e₀.col) := not_lt.mpr e₀.col_le_row
  have hcne1 : e₀.col ≠ 1 := by omega
  by_cases hur : u.row = e₀.row
  · by_cases hu0 : u = e₀
    · subst hu0
      have hne1 : u ≠ e₁ := fun h => by have := congrArg Idx.col h; simp [e₁] at this; omega
      simp [basisPartMat, hnot_lt, hne1, hcne1]
    · by_cases hu1 : u = e₁
      · subst hu1
        have hne0 : e₁ ≠ e₀ := fun h => by have := congrArg Idx.col h; simp [e₁] at this; omega
        have hcne : (1 : ℕ) ≠ e₀.col := by omega
        simp [basisPartMat, hnot_lt, e₁, hcne, hne0]
      · have hne_c0 : u.col ≠ e₀.col := fun hc => hu0 (Idx.ext hur hc)
        have hne_c1 : u.col ≠ 1 := fun hc => hu1 (Idx.ext hur hc)
        simp [basisPartMat, hnot_lt, hur, hu0, hu1, hne_c0, hne_c1]
  · have hne0 : u ≠ e₀ := fun h => hur (congrArg Idx.row h)
    have hne1 : u ≠ e₁ := fun h => hur (by simpa [e₁] using congrArg Idx.row h)
    simp [basisPartMat, hur, hne0, hne1]

/-- **Affine hull and dimension of `O^{=}_{p,q}` (Kaibel–Peinhardt–Pfetsch 2011, p. 11):**
For `1 ≤ q ≤ p`, `aff(O^{=}_{p,q}) = {x : ∀ i ∈ [p], x(row_i) = 1}` and `dim(O^{=}_{p,q}) = |I_{p,q}| - p`. -/
theorem affHull_partitioningOrbitope {p q : ℕ} (hpq : q ≤ p) (hq : 1 ≤ q) :
    affHull (PartitioningOrbitope p q) = partAffSubspace p q ∧
    polyDim (PartitioningOrbitope p q) = idxCard p q - p := by
  have h0p : 1 ≤ p := le_trans hq hpq
  let xBase : Idx p q → ℚ := fun u => if u.col = 1 then 1 else 0
  have hxBase_part : IsPartitioningMatrix p q xBase := by
    refine ⟨(isPackingMatrix_iff_prevCol xBase).mpr ⟨fun u => by
      dsimp [xBase]; split_ifs <;> [right; left] <;> rfl, fun i => ?_, fun u hc2 hu1 => ?_⟩,
      fun i hi1 hip => ?_⟩
    · by_cases hi : 1 ≤ i ∧ i ≤ p
      · let u0 : Idx p q := ⟨i, 1, hi.1, hi.2, le_rfl, hi.1, hq⟩
        have hu0 : u0 ∈ rowSet p q i := mem_rowSet.mpr rfl
        rw [← Finset.add_sum_erase _ _ hu0]
        have h1 : xBase u0 = 1 := by simp [xBase, u0]
        have h0 : ∑ u ∈ (rowSet p q i).erase u0, xBase u = 0 :=
          Finset.sum_eq_zero fun u hu => by
            have hc : u.col ≠ 1 := fun h =>
              (Finset.mem_erase.mp hu).1 (Idx.ext (mem_rowSet.mp (Finset.mem_erase.mp hu).2) h)
            simp [xBase, hc]
        linarith
      · have hemp : rowSet p q i = ∅ := by
          ext u; simp only [mem_rowSet, Finset.notMem_empty, iff_false]
          intro hr; exact hi ⟨hr ▸ u.row_pos, hr ▸ u.row_le⟩
        simp [hemp]
    · simp only [xBase] at hu1; split_ifs at hu1 with h; omega; norm_num at hu1
    · let u0 : Idx p q := ⟨i, 1, hi1, hip, le_rfl, hi1, hq⟩
      have hu0 : u0 ∈ rowSet p q i := mem_rowSet.mpr rfl
      rw [← Finset.add_sum_erase _ _ hu0]
      have h1 : xBase u0 = 1 := by simp [xBase, u0]
      have h0 : ∑ u ∈ (rowSet p q i).erase u0, xBase u = 0 :=
        Finset.sum_eq_zero fun u hu => by
          have hc : u.col ≠ 1 := fun h =>
            (Finset.mem_erase.mp hu).1 (Idx.ext (mem_rowSet.mp (Finset.mem_erase.mp hu).2) h)
          simp [xBase, hc]
      linarith
  have hxBase_mem : xBase ∈ PartitioningOrbitope p q := subset_convexHull ℚ _ hxBase_part
  let phi : (Idx p q → ℚ) →ₗ[ℚ] (Fin p → ℚ) :=
    { toFun := fun d i => ∑ e ∈ rowSet p q (i.val + 1), d e
      map_add' := fun a b => by ext i; simp [Finset.sum_add_distrib]
      map_smul' := fun c a => by ext i; simp [Finset.mul_sum] }
  have hdir_eq_ker : dirSubspace (PartitioningOrbitope p q) = LinearMap.ker phi := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro d ⟨u, hu, v, hv, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      ext i
      simp only [phi, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Finset.sum_sub_distrib, Pi.zero_apply]
      have hu_eq : ∑ e ∈ rowSet p q (i.val + 1), u e = 1 := by
        have huQ := partitioningOrbitope_subset_QEq hpq hu
        exact huQ.2 (i.val + 1) (by omega) i.isLt
      have hv_eq : ∑ e ∈ rowSet p q (i.val + 1), v e = 1 := by
        have hvQ := partitioningOrbitope_subset_QEq hpq hv
        exact hvQ.2 (i.val + 1) (by omega) i.isLt
      linarith
    · intro d hd
      rw [LinearMap.mem_ker] at hd
      have hdecomp : d = ∑ e ∈ Finset.univ.filter (fun u : Idx p q => 2 ≤ u.col),
          d e • (Pi.single e (1 : ℚ) -
            Pi.single (⟨e.row, 1, e.row_pos, e.row_le, le_rfl, e.row_pos, hq⟩ : Idx p q) (1 : ℚ)) := by
        ext u
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.single_apply]
        by_cases hc2 : 2 ≤ u.col
        · have hu_mem : u ∈ Finset.univ.filter (fun e : Idx p q => 2 ≤ e.col) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ u, hc2⟩
          rw [Finset.sum_eq_single u]
          · have hne1 : u ≠ ⟨u.row, 1, u.row_pos, u.row_le, le_rfl, u.row_pos, hq⟩ := fun h => by
              have hc := congrArg Idx.col h; simp at hc; omega
            simp [hne1]
          · intro e he hne
            have hc2e : 2 ≤ e.col := (Finset.mem_filter.mp he).2
            have hne1 : u ≠ ⟨e.row, 1, e.row_pos, e.row_le, le_rfl, e.row_pos, hq⟩ := fun h => by
              have hc := congrArg Idx.col h; simp at hc; omega
            simp [hne.symm, hne1]
          · intro hm; exact False.elim (hm hu_mem)
        · have hc1 : u.col = 1 := by have := u.col_pos; omega
          have hrow_sum := congrFun hd ⟨u.row - 1, by have := u.row_pos; have := u.row_le; omega⟩
          simp only [phi, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hrow_sum
          have hidx_r : u.row - 1 + 1 = u.row := by have := u.row_pos; omega
          rw [hidx_r] at hrow_sum
          have hu_eq : u = ⟨u.row, 1, u.row_pos, u.row_le, le_rfl, u.row_pos, hq⟩ :=
            Idx.ext rfl hc1
          have hrow_split : d u + ∑ e ∈ (rowSet p q u.row).filter (fun e : Idx p q => 2 ≤ e.col), d e = 0 := by
            have hpart_row : rowSet p q u.row =
                insert u ((rowSet p q u.row).filter (fun e : Idx p q => 2 ≤ e.col)) := by
              ext e
              simp only [mem_rowSet, Finset.mem_insert, Finset.mem_filter]
              constructor
              · intro hr
                by_cases h2 : 2 ≤ e.col
                · exact Or.inr ⟨hr, h2⟩
                · left; exact Idx.ext (hr.trans rfl) (by have := e.col_pos; omega)
              · rintro (rfl | ⟨hr, _⟩); exact rfl; exact hr
            have hnot : u ∉ (rowSet p q u.row).filter (fun e : Idx p q => 2 ≤ e.col) := by
              simp [Finset.mem_filter, hc1]
            rw [hpart_row, Finset.sum_insert hnot] at hrow_sum
            exact hrow_sum
          have hfilt_eq : ∑ e ∈ Finset.univ.filter (fun e : Idx p q => 2 ≤ e.col),
              d e * ((if u = e then (1 : ℚ) else 0) -
                if u = ⟨e.row, 1, e.row_pos, e.row_le, le_rfl, e.row_pos, hq⟩ then 1 else 0) =
              - ∑ e ∈ (rowSet p q u.row).filter (fun e : Idx p q => 2 ≤ e.col), d e := by
            let F2 := Finset.univ.filter (fun e : Idx p q => 2 ≤ e.col)
            have hterm : ∀ e : Idx p q, e ∈ F2 →
                d e * ((if u = e then (1 : ℚ) else 0) -
                  if u = ⟨e.row, 1, e.row_pos, e.row_le, le_rfl, e.row_pos, hq⟩ then 1 else 0) =
                (if e.row = u.row then -d e else 0) := by
              intro e he
              have hc2e : 2 ≤ e.col := (Finset.mem_filter.mp he).2
              have hne_u : u ≠ e := fun h => by have := congrArg Idx.col h; omega
              have hiff : u = ⟨e.row, 1, e.row_pos, e.row_le, le_rfl, e.row_pos, hq⟩ ↔ e.row = u.row :=
                ⟨fun h => (congrArg Idx.row h).symm, fun hr => Idx.ext hr.symm hc1⟩
              by_cases hr : e.row = u.row
              · have hu1 : u = ⟨e.row, 1, e.row_pos, e.row_le, le_rfl, e.row_pos, hq⟩ := hiff.mpr hr
                split_ifs <;> first | contradiction | ring
              · have hu1 : u ≠ ⟨e.row, 1, e.row_pos, e.row_le, le_rfl, e.row_pos, hq⟩ :=
                  fun h => hr (hiff.mp h)
                split_ifs <;> first | contradiction | ring
            rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
            have hfilts : F2.filter (fun e : Idx p q => e.row = u.row) =
                (rowSet p q u.row).filter (fun e : Idx p q => 2 ≤ e.col) := by
              ext e
              simp only [F2, Finset.mem_filter, Finset.mem_univ, true_and, mem_rowSet]
              exact and_comm
            rw [hfilts, Finset.sum_neg_distrib]
          linarith
      rw [hdecomp]
      refine Submodule.sum_mem _ fun e he => Submodule.smul_mem _ _ ?_
      have hc2 : 2 ≤ e.col := (Finset.mem_filter.mp he).2
      rw [← basisPartMat_sub hq hc2]
      exact sub_mem_dirSubspace
        (subset_convexHull ℚ _ (basisPartMat_isPartitioning hq hc2 true))
        (subset_convexHull ℚ _ (basisPartMat_isPartitioning hq hc2 false))
  have haff : affHull (PartitioningOrbitope p q) = partAffSubspace p q := by
    ext z
    constructor
    · rintro ⟨x₀, hx₀, hzx⟩ i hi1 hip
      have hz_d : z - x₀ ∈ LinearMap.ker phi := hdir_eq_ker ▸ hzx
      rw [LinearMap.mem_ker] at hz_d
      have hdiff := congrFun hz_d ⟨i - 1, by omega⟩
      simp only [phi, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Finset.sum_sub_distrib,
        Pi.zero_apply] at hdiff
      have hidx : i - 1 + 1 = i := by omega
      rw [hidx] at hdiff
      have hx0_row := (partitioningOrbitope_subset_QEq hpq hx₀).2 i hi1 hip
      linarith
    · intro hz
      refine ⟨xBase, hxBase_mem, ?_⟩
      rw [hdir_eq_ker, LinearMap.mem_ker]
      ext i
      simp only [phi, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Finset.sum_sub_distrib,
        Pi.zero_apply]
      have hz_r := hz (i.val + 1) (by omega) i.isLt
      have hx_r := hxBase_part.2 (i.val + 1) (by omega) i.isLt
      linarith
  have hsurj : LinearMap.range phi = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro b
    refine ⟨fun u => if u.col = 1 then b ⟨u.row - 1, by have := u.row_pos; have := u.row_le; omega⟩ else 0, ?_⟩
    ext i
    simp only [phi, LinearMap.coe_mk, AddHom.coe_mk]
    let u0 : Idx p q := ⟨i.val + 1, 1, by omega, i.isLt, le_rfl, by omega, hq⟩
    have hu0 : u0 ∈ rowSet p q (i.val + 1) := mem_rowSet.mpr rfl
    rw [← Finset.add_sum_erase _ _ hu0]
    have hrest : ∑ u ∈ (rowSet p q (i.val + 1)).erase u0,
        (if u.col = 1 then b ⟨u.row - 1, by have := u.row_pos; have := u.row_le; omega⟩ else 0) = 0 := by
      refine Finset.sum_eq_zero fun u hu => ?_
      have hc : u.col ≠ 1 := fun h => (Finset.mem_erase.mp hu).1
        (Idx.ext (mem_rowSet.mp (Finset.mem_erase.mp hu).2) h)
      simp [hc]
    simp [u0, hrest]
  have hdim : polyDim (PartitioningOrbitope p q) = idxCard p q - p := by
    unfold polyDim
    rw [hdir_eq_ker]
    have hrn := LinearMap.finrank_range_add_finrank_ker phi
    rw [hsurj, finrank_top, Module.finrank_fin_fun, Module.finrank_pi_fintype] at hrn
    simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
      card_idx_eq hpq] at hrn
    omega
  exact ⟨haff, hdim⟩

/-- Index type for the complete shifted-column inequality system `S_{SCI}` (Section 4.2, p. 10):
nonnegativity (`x_e ≥ 0`), row-sum upper (`x(row_i) ≤ 1`), row-sum lower (`-x(row_i) ≤ -1`),
and all shifted-column inequalities `x(bar_{i,j}) - x(S) ≤ 0`. -/
abbrev SSCIIdx (p q : ℕ) :=
  Idx p q ⊕ Fin p ⊕ Fin p ⊕ {es : Idx p q × Finset (Idx p q) // IsShiftedColumnFor es.1 es.2}

/-- Index type for the column-inequality subsystem `S_{CI}` (Section 4.2, p. 10):
nonnegativity, row-sum equations, and column inequalities `x(bar_{i,j}) - x(col_{i-1, j-1}) ≤ 0`. -/
abbrev SCIIdx (p q : ℕ) :=
  Idx p q ⊕ Fin p ⊕ Fin p ⊕ {e : Idx p q // 2 ≤ e.col}

/-- Rational linear constraint family for `S_{SCI}`. -/
def ssciConstraint (p q : ℕ) : SSCIIdx p q → LinConstraint (Idx p q)
  | Sum.inl e => ⟨fun u => if u = e then -1 else 0, 0⟩
  | Sum.inr (Sum.inl i) => ⟨fun u => if u ∈ rowSet p q (i.val + 1) then 1 else 0, 1⟩
  | Sum.inr (Sum.inr (Sum.inl i)) => ⟨fun u => if u ∈ rowSet p q (i.val + 1) then -1 else 0, -1⟩
  | Sum.inr (Sum.inr (Sum.inr ⟨⟨e, S⟩, _⟩)) =>
      ⟨fun u => (if u ∈ barSet p q e.row e.col then 1 else 0) - (if u ∈ S then 1 else 0), 0⟩

/-- Rational linear constraint family for `S_{CI}`. -/
def sciConstraint (p q : ℕ) : SCIIdx p q → LinConstraint (Idx p q)
  | Sum.inl e => ⟨fun u => if u = e then -1 else 0, 0⟩
  | Sum.inr (Sum.inl i) => ⟨fun u => if u ∈ rowSet p q (i.val + 1) then 1 else 0, 1⟩
  | Sum.inr (Sum.inr (Sum.inl i)) => ⟨fun u => if u ∈ rowSet p q (i.val + 1) then -1 else 0, -1⟩
  | Sum.inr (Sum.inr (Sum.inr ⟨e, _⟩)) =>
      ⟨fun u => (if u ∈ barSet p q e.row e.col then 1 else 0) -
        (if u ∈ colSet p q (e.row - 1) (e.col - 1) then 1 else 0), 0⟩

/-- Helper evaluating indicator sums for `dotQ`. -/
private theorem dotQ_ite_one {p q : ℕ} (S : Finset (Idx p q)) (x : Idx p q → ℚ) :
    dotQ (fun u => if u ∈ S then (1 : ℚ) else 0) x = ∑ u ∈ S, x u := by
  unfold dotQ
  calc ∑ u : Idx p q, (if u ∈ S then (1 : ℚ) else 0) * x u
      = ∑ u : Idx p q, if u ∈ S then x u else 0 :=
        Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
    _ = ∑ u ∈ S, x u := by
        rw [← Finset.sum_filter]
        congr 1; ext u; simp

/-- Every `x ∈ PartitioningOrbitope p q` satisfies all constraints of `SSCI` and `SCI`. -/
theorem partitioningOrbitope_subset_ssci {p q : ℕ} (hpq : q ≤ p) (r : SSCIIdx p q) :
    PartitioningOrbitope p q ⊆ singleConstraintPolytope (ssciConstraint p q r) := by
  intro x hx
  have hxQ := partitioningOrbitope_subset_QEq hpq hx
  refine ⟨fun u => ⟨hxQ.1.1 u, ?_⟩, ?_⟩
  · have hrow := hxQ.1.2.1 u.row
    have hu : u ∈ rowSet p q u.row := mem_rowSet.mpr rfl
    have hnn : ∀ v ∈ rowSet p q u.row, 0 ≤ x v := fun v _ => hxQ.1.1 v
    have hle := Finset.single_le_sum hnn hu
    linarith
  · rcases r with e | i | i | ⟨⟨e, S⟩, hsci⟩
    · simp only [ssciConstraint, dotQ]
      rw [Finset.sum_eq_single e]
      · simp [hxQ.1.1 e]
      · intro u _ hne; simp [hne]
      · intro hm; exact False.elim (hm (Finset.mem_univ e))
    · change dotQ (fun u => if u ∈ rowSet p q (i.val + 1) then (1 : ℚ) else 0) x ≤ 1
      rw [dotQ_ite_one]
      exact hxQ.1.2.1 (i.val + 1)
    · change dotQ (fun u => if u ∈ rowSet p q (i.val + 1) then (-1 : ℚ) else 0) x ≤ -1
      have heq : dotQ (fun u => if u ∈ rowSet p q (i.val + 1) then (-1 : ℚ) else 0) x =
          - dotQ (fun u => if u ∈ rowSet p q (i.val + 1) then (1 : ℚ) else 0) x := by
        unfold dotQ; rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun u _ => by dsimp only; split_ifs <;> ring
      rw [heq, dotQ_ite_one]
      linarith [hxQ.2 (i.val + 1) (by omega) i.isLt]
    · change dotQ (fun u => (if u ∈ barSet p q e.row e.col then (1 : ℚ) else 0) -
          (if u ∈ S then 1 else 0)) x ≤ 0
      have heq : dotQ (fun u => (if u ∈ barSet p q e.row e.col then (1 : ℚ) else 0) -
          (if u ∈ S then 1 else 0)) x =
          (∑ u ∈ barSet p q e.row e.col, x u) - ∑ u ∈ S, x u := by
        calc dotQ (fun u => (if u ∈ barSet p q e.row e.col then (1 : ℚ) else 0) -
              (if u ∈ S then 1 else 0)) x
            = dotQ (fun u => if u ∈ barSet p q e.row e.col then 1 else 0) x -
                dotQ (fun u => if u ∈ S then 1 else 0) x := by
              unfold dotQ; rw [← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun u _ => by ring
          _ = (∑ u ∈ barSet p q e.row e.col, x u) - ∑ u ∈ S, x u := by
              rw [dotQ_ite_one, dotQ_ite_one]
      rw [heq]
      linarith [hxQ.1.2.2 e S hsci]

/-- Column inequalities are a subsystem of `SSCI`, so `O^{=}_{p,q}` satisfies every `SCI`. -/
theorem colSet_isShiftedColumnFor {p q : ℕ} {e : Idx p q} (hc2 : 2 ≤ e.col) :
    IsShiftedColumnFor e (colSet p q (e.row - 1) (e.col - 1)) := by
  let eDiag : Idx p q := ⟨e.row - 1, e.col - 1, by have := e.row_pos; have := e.col_pos; have := e.col_le_row; omega,
    by have := e.row_le; omega, by omega, by have := e.col_le_row; omega, by have := e.col_le_q; omega⟩
  let Γ := colPath eDiag
  refine ⟨hc2, Γ, rfl, eDiag.col_pos, rfl, ?_⟩
  ext u
  simp only [Γ, colPath, GridPath.sIdxSet, GridPath.sSet, Finset.mem_filter, Finset.mem_univ,
    true_and, Idx.toGridNode, mem_colSet, eDiag]
  constructor
  · rintro ⟨_, h2, hc, _⟩; exact ⟨hc, h2⟩
  · rintro ⟨hc, h2⟩
    refine ⟨by have := u.col_le_row; omega, h2, hc, ?_⟩
    by_cases hsr : u.row = e.col - 1
    · exact Or.inl hsr
    · exact Or.inr ⟨by have := u.col_le_row; omega, hc.symm⟩

/-- Every `x ∈ PartitioningOrbitope p q` satisfies every `SCI` constraint. -/
theorem partitioningOrbitope_subset_sci {p q : ℕ} (hpq : q ≤ p) (r : SCIIdx p q) :
    PartitioningOrbitope p q ⊆ singleConstraintPolytope (sciConstraint p q r) := by
  rcases r with e | i | i | ⟨e, hc2⟩
  · exact partitioningOrbitope_subset_ssci hpq (Sum.inl e)
  · exact partitioningOrbitope_subset_ssci hpq (Sum.inr (Sum.inl i))
  · exact partitioningOrbitope_subset_ssci hpq (Sum.inr (Sum.inr (Sum.inl i)))
  · exact partitioningOrbitope_subset_ssci hpq
      (Sum.inr (Sum.inr (Sum.inr ⟨⟨e, colSet p q (e.row - 1) (e.col - 1)⟩, colSet_isShiftedColumnFor hc2⟩)))

private def partFaceWitness {α : Type*} [DecidableEq α] (I₁ : Finset α) (k : α) (b : ℚ) : α → ℚ :=
  fun i => if i ∈ I₁ then 1 else if i = k then b else 0

private theorem partFaceWitness_mem {α : Type*} [DecidableEq α] {I₀ I₁ : Finset α} (hdisj : Disjoint I₀ I₁)
    (k : α) (hk0 : k ∉ I₀) (_hk1 : k ∉ I₁) {b : ℚ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    partFaceWitness I₁ k b ∈ cubeFace I₀ I₁ := by
  refine ⟨fun i => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · unfold partFaceWitness
    split_ifs <;> constructor <;> linarith
  · unfold partFaceWitness
    have hnot1 : i ∉ I₁ := Finset.disjoint_left.mp hdisj hi
    have hne : i ≠ k := fun h => hk0 (h ▸ hi)
    simp [hnot1, hne]
  · unfold partFaceWitness
    simp [hi]

private theorem partFaceWitness_binary {α : Type*} [DecidableEq α] (I₁ : Finset α) (k : α) {b : ℚ}
    (hb : b = 0 ∨ b = 1) : partFaceWitness I₁ k b ∈ binaryPoints α := by
  intro i
  unfold partFaceWitness
  split_ifs
  · right; rfl
  · exact hb
  · left; rfl

/-- **Theorem 3, Part (2) (Kaibel–Peinhardt–Pfetsch 2011, p. 11):** For every `1 ≤ q ≤ p` and
every cube face `F`, sequential fixing with `S_{SCI}` relative to `aff(O^{=}_{p,q})` equals
simultaneous fixing on `O^{=}_{p,q}`: `Fix^{aff(O^{=})}_F(S_{SCI}) = Fix_F(O^{=}_{p,q})`. -/
theorem thm3_part2_aff_ssci_eq_sim {p q : ℕ} (hpq : q ≤ p) (hq : 1 ≤ q)
    {F : Set (Idx p q → ℚ)} (hF : IsCubeFace F) :
    RelSeqFix (partAffSubspace p q) (fun r => singleConstraintPolytope (ssciConstraint p q r)) F =
      FixFace (PartitioningOrbitope p q) F := by
  let _ : DecidablePred (fun es : Idx p q × Finset (Idx p q) => IsShiftedColumnFor es.1 es.2) :=
    Classical.decPred _
  apply Set.Subset.antisymm
  · rcases hF with rfl | ⟨I₀, I₁, hdisj, rfl⟩
    · exact Set.Subset.trans (relSeqFix_subset _ _ _) (Set.empty_subset _)
    · let S := partAffSubspace p q
      let P_fam := fun r => singleConstraintPolytope (ssciConstraint p q r)
      let Rel := RelSeqFix S P_fam (cubeFace I₀ I₁)
      have hRel_closed := relSeqFix_isRelSeqClosed S P_fam (isCubeFace_cubeFace hdisj)
      have hRel_sub : Rel ⊆ cubeFace I₀ I₁ := relSeqFix_subset S P_fam (cubeFace I₀ I₁)
      by_cases hRel_ne : (Rel ∩ binaryPoints (Idx p q)).Nonempty
      · rcases hRel_closed.1 with hemp | ⟨J₀, J₁, hdisjJ, hRel_eq⟩
        · exfalso; have hemp : (∅ : Set (Idx p q → ℚ)) = Rel := hemp.symm
          rw [← hemp, Set.empty_inter] at hRel_ne; exact hRel_ne.ne_empty rfl
        have hRel_eq : cubeFace J₀ J₁ = Rel := hRel_eq.symm
        have hvalidJ : ValidPartFix p q J₀ J₁ := by
          refine ⟨fun i hi1 hip => ?_, fun e he1 e' he' hne => ?_⟩
          · by_contra hgt
            have hsub_row : rowSet p q i ⊆ J₀ := by
              have hcard_le : (J₀ ∩ rowSet p q i).card ≤ (rowSet p q i).card :=
                Finset.card_le_card Finset.inter_subset_right
              rw [card_rowSet hi1 hip] at hcard_le
              have heq_row : J₀ ∩ rowSet p q i = rowSet p q i :=
                Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [card_rowSet hi1 hip]; omega)
              intro u hu; rw [← heq_row] at hu; exact (Finset.mem_inter.mp hu).1
            have hstep : relSeqStep S (P_fam (Sum.inr (Sum.inl ⟨i - 1, by omega⟩))) Rel = Rel :=
  hRel_closed.2 (Sum.inr (Sum.inl ⟨i - 1, by omega⟩))
            rcases cubeFace_nonempty hdisjJ with ⟨wb, hwb, _⟩
            have hfix_empty : relSeqStep S (P_fam (Sum.inr (Sum.inl ⟨i - 1, by omega⟩))) Rel = ∅ := by
              rw [relSeqStep, fixFace_empty_iff]
              ext z; simp only [Set.mem_empty_iff_false, iff_false]
              rintro ⟨⟨⟨_, hzS⟩, hzRel⟩, _⟩
              have hz_row := hzS i hi1 hip
              have hz0 : ∑ u ∈ rowSet p q i, z u = 0 := Finset.sum_eq_zero fun u hu => by
                rw [← hRel_eq] at hzRel; exact hzRel.2.1 u (hsub_row hu)
              linarith
            rw [hfix_empty] at hstep
            rw [hRel_eq, ← hstep] at hwb
            exact hwb
          · by_contra hnot0
            have hmem_face := partFaceWitness_mem hdisjJ e' hnot0 (fun hm => by
              obtain ⟨wb, hwb, _⟩ := cubeFace_nonempty hdisjJ
              have hstep : relSeqStep S (P_fam (Sum.inr (Sum.inl ⟨e.row - 1,
                  by have := e.row_pos; have := e.row_le; omega⟩))) Rel = Rel :=
                hRel_closed.2
                  (Sum.inr (Sum.inl ⟨e.row - 1, by have := e.row_pos; have := e.row_le; omega⟩))
              have hfix_empty : relSeqStep S
                  (P_fam (Sum.inr (Sum.inl ⟨e.row - 1, by have := e.row_pos; have := e.row_le; omega⟩))) Rel = ∅ := by
                rw [relSeqStep, fixFace_empty_iff]
                ext z; simp only [Set.mem_empty_iff_false, iff_false]
                rintro ⟨⟨⟨_, hzS⟩, hzRel⟩, hzbin⟩
                have hz_row := hzS e.row e.row_pos e.row_le
                rw [← hRel_eq] at hzRel
                have hz_e1 := hzRel.2.2 e he1
                have hz_e'1 := hzRel.2.2 e' hm
                have hsub2 : ({e, e'} : Finset (Idx p q)) ⊆ rowSet p q e.row := by
                  intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                  rcases hu with rfl | rfl; exact mem_rowSet.mpr rfl; exact he'
                have hnn : ∀ u ∈ rowSet p q e.row, 0 ≤ z u := fun u _ => (binaryPoints_subset_Cube _ hzbin u).1
                have hsum2 : z e + z e' ≤ ∑ u ∈ rowSet p q e.row, z u := by
                  calc z e + z e' = ∑ u ∈ ({e, e'} : Finset (Idx p q)), z u := (Finset.sum_pair hne.symm).symm
                    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun u hu _ => hnn u hu
                linarith
              rw [hfix_empty] at hstep; rw [hRel_eq, ← hstep] at hwb; exact hwb)
              (by norm_num : (0 : ℚ) ≤ 1) le_rfl
            have hstep : relSeqStep S (P_fam (Sum.inr (Sum.inl ⟨e.row - 1,
                by have := e.row_pos; have := e.row_le; omega⟩))) Rel = Rel :=
              hRel_closed.2
                (Sum.inr (Sum.inl ⟨e.row - 1, by have := e.row_pos; have := e.row_le; omega⟩))
            have hfix_e' : ∀ z ∈ P_fam (Sum.inr (Sum.inl ⟨e.row - 1, by
                have := e.row_pos; have := e.row_le; omega⟩)) ∩ S ∩ Rel ∩ binaryPoints (Idx p q),
                z e' = 0 := by
              intro z hz
              have hz_row := hz.1.1.2 e.row e.row_pos e.row_le
              rw [← hRel_eq] at hz
              have hze1 := hz.1.2.2.2 e he1
              have he_mem : e ∈ rowSet p q e.row := mem_rowSet.mpr rfl
              have hsub2 : ({e, e'} : Finset (Idx p q)) ⊆ rowSet p q e.row := by
                intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                rcases hu with rfl | rfl; exact he_mem; exact he'
              have hnn : ∀ u ∈ rowSet p q e.row, 0 ≤ z u := fun u _ => (binaryPoints_subset_Cube _ hz.2 u).1
              have hsum2 : z e + z e' ≤ ∑ u ∈ rowSet p q e.row, z u := by
                calc z e + z e' = ∑ u ∈ ({e, e'} : Finset (Idx p q)), z u := (Finset.sum_pair hne.symm).symm
                  _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun u hu _ => hnn u hu
              have hnn' := hnn e' he'
              linarith
            have he'0 : partFaceWitness J₁ e' 1 e' = 0 := by
              have hsub_G : P_fam (Sum.inr (Sum.inl ⟨e.row - 1, by
                  have := e.row_pos; have := e.row_le; omega⟩)) ∩ S ∩ Rel ∩ binaryPoints (Idx p q) ⊆
                  cubeFace (insert e' J₀) J₁ := by
                intro z hz
                have hze' := hfix_e' z hz
                rw [← hRel_eq] at hz
                refine ⟨binaryPoints_subset_Cube _ hz.2, fun u hu => ?_, hz.1.2.2.2⟩
                rcases Finset.mem_insert.mp hu with rfl | hu0
                · exact hze'
                · exact hz.1.2.2.1 u hu0
              have hdisj_ins : Disjoint (insert e' J₀) J₁ := Finset.disjoint_insert_left.mpr ⟨by
                intro hm
                have hne_rel : (P_fam (Sum.inr (Sum.inl ⟨e.row - 1, by
                    have := e.row_pos; have := e.row_le; omega⟩)) ∩ S ∩ Rel ∩ binaryPoints (Idx p q)).Nonempty := by
                  by_contra hemp_s
                  rw [Set.not_nonempty_iff_eq_empty] at hemp_s
                  have hfe := fixFace_empty_iff.mpr hemp_s
                  change relSeqStep S (P_fam (Sum.inr (Sum.inl ⟨e.row - 1, by
                    have := e.row_pos; have := e.row_le; omega⟩))) Rel = ∅ at hfe
                  rw [hstep] at hfe
                  rcases cubeFace_nonempty hdisjJ with ⟨wb, hwb, _⟩
                  rw [hRel_eq, hfe] at hwb; exact hwb
                rcases hne_rel with ⟨z, hz⟩
                have hze'0 := hfix_e' z hz
                rw [← hRel_eq] at hz
                linarith [hz.1.2.2.2 e' hm], hdisjJ⟩
              have hmem_rel : partFaceWitness J₁ e' 1 ∈ Rel := by
                rw [← hRel_eq]; exact hmem_face
              rw [← hstep, relSeqStep] at hmem_rel
              have := (Set.mem_iInter.mp ((Set.mem_iInter.mp ((Set.mem_iInter.mp hmem_rel)
                (cubeFace (insert e' J₀) J₁))) (isCubeFace_cubeFace hdisj_ins))) hsub_G
              exact this.2.1 e' (Finset.mem_insert_self _ _)
            simp [partFaceWitness] at he'0
        have hleJ : ∀ i, 1 ≤ i → i ≤ p → muVal p q J₀ i ≤ alphaVal p q J₀ i := by
          intro i hi1 hip
          by_contra hgt
          push Not at hgt
          have hgam_or : i ∈ gammaSet p q J₀ ∨ i ∉ gammaSet p q J₀ := em _
          have hms := muVal_spec hq hi1 hip (hvalidJ.1 i hi1 hip)
          have hmu_le_q : muVal p q J₀ i ≤ q := le_trans hms.2.2.1 (Nat.min_le_right i q)
          have hmu_le_i : muVal p q J₀ i ≤ i := le_trans hms.2.2.1 (Nat.min_le_left i q)
          let eMu : Idx p q := ⟨i, muVal p q J₀ i, hi1, hip, hms.2.1, hmu_le_i, hmu_le_q⟩
          have heMu_not : eMu ∉ J₀ := fun hm => by
            have ht := idxMem_eq_true_iff.mpr hm; dsimp [eMu] at ht; rw [hms.2.2.2.1] at ht; cases ht
          have hi2 : 2 ≤ i := by
            by_contra hlt2; have hi_1 : i = 1 := by omega
            subst hi_1; have h1 : alphaVal p q J₀ 1 = 1 := rfl; omega
          have hne1_of_ng : i ∉ gammaSet p q J₀ → alphaVal p q J₀ i + 2 ≤ muVal p q J₀ i := by
            intro hng
            have hne_j : muVal p q J₀ i ≠ alphaVal p q J₀ i + 1 := by
              intro heq
              have hlt_a : alphaVal p q J₀ i < qBound q i := lt_of_lt_of_le hgt hms.2.2.1
              have hm_j := not_mem_gamma_mem_I0 hq hi2 hip hng hlt_a
              rw [← heq] at hm_j
              rw [hm_j] at hms; cases hms.2.2.2.1
            omega
          have ha_pos := alphaVal_pos p q J₀ hi1
          let eBar : Idx p q := if hg : i ∈ gammaSet p q J₀ then
            ⟨i, alphaVal p q J₀ i + 1, hi1, hip, by omega,
              le_trans hgt hmu_le_i, le_trans hgt hmu_le_q⟩
          else
            ⟨i, alphaVal p q J₀ i + 2, hi1, hip, by omega,
              le_trans (hne1_of_ng hg) hmu_le_i, le_trans (hne1_of_ng hg) hmu_le_q⟩
          have heBar_row : eBar.row = i := by dsimp [eBar]; split_ifs <;> rfl
          have hbar_spec : (eBar.row ∈ gammaSet p q J₀ ∧ eBar.col = alphaVal p q J₀ eBar.row + 1) ∨
              (eBar.row ∉ gammaSet p q J₀ ∧ eBar.col = alphaVal p q J₀ eBar.row + 2) := by
            by_cases hg : i ∈ gammaSet p q J₀
            · left; refine ⟨heBar_row.symm ▸ hg, ?_⟩
              dsimp [eBar]; split_ifs; rfl
            · right; refine ⟨heBar_row.symm ▸ hg, ?_⟩
              dsimp [eBar]; split_ifs; rfl
          obtain ⟨hsci, hsub_S⟩ := (remark4_shiftedCol hq J₀).2 eBar (heBar_row ▸ hi2) hbar_spec
          let r_sci : SSCIIdx p q := Sum.inr (Sum.inr (Sum.inr ⟨⟨eBar, shiftedColSet p q J₀ (eBar.row - 1)⟩, hsci⟩))
          have hstep_emp : relSeqStep S (P_fam r_sci) Rel = ∅ := by
            rw [relSeqStep, fixFace_empty_iff]
            ext z
            simp only [Set.mem_empty_iff_false, iff_false]
            rintro ⟨⟨⟨hzP, hzS⟩, hzRel⟩, _⟩
            rw [← hRel_eq] at hzRel
            have hz_row := hzS i hi1 hip
            have hz_bar1 : ∑ u ∈ barSet p q eBar.row eBar.col, z u = 1 := by
              have hsub_bar : rowSet p q i \ barSet p q eBar.row eBar.col ⊆ J₀ := by
                intro u hu
                have hu_row := (Finset.mem_sdiff.mp hu).1
                have hu_nbar := (Finset.mem_sdiff.mp hu).2
                have hu_lt : u.col < muVal p q J₀ i := by
                  have hur := mem_rowSet.mp hu_row
                  have hnc : ¬ eBar.col ≤ u.col := fun hc => hu_nbar (mem_barSet.mpr ⟨hur.trans heBar_row.symm, hc⟩)
                  by_cases hg : i ∈ gammaSet p q J₀
                  · have hcol : eBar.col = alphaVal p q J₀ i + 1 := by dsimp [eBar]; split_ifs; rfl
                    omega
                  · have h2 := hne1_of_ng hg
                    have hcol : eBar.col = alphaVal p q J₀ i + 2 := by dsimp [eBar]; split_ifs; rfl
                    omega
                exact idxMem_eq_true_iff.mp (by rw [mem_rowSet.mp hu_row]; exact hms.2.2.2.2 u.col u.col_pos hu_lt)
              have hbar_sub : barSet p q eBar.row eBar.col ⊆ rowSet p q i :=
                by rw [heBar_row]; exact barSet_subset_rowSet p q i eBar.col
              rw [← Finset.sum_sdiff hbar_sub] at hz_row
              have hsdiff0 : ∑ u ∈ rowSet p q i \ barSet p q eBar.row eBar.col, z u = 0 :=
                Finset.sum_eq_zero fun u hu => hzRel.2.1 u (hsub_bar hu)
              linarith
            have hz_S0 : ∑ u ∈ shiftedColSet p q J₀ (eBar.row - 1), z u = 0 :=
              Finset.sum_eq_zero fun u hu => hzRel.2.1 u (hsub_S hu)
            have hz_ineq := hzP.2
            change dotQ (ssciConstraint p q r_sci).coeff z ≤ 0 at hz_ineq
            have heval : dotQ (ssciConstraint p q r_sci).coeff z =
                (∑ u ∈ barSet p q eBar.row eBar.col, z u) - ∑ u ∈ shiftedColSet p q J₀ (eBar.row - 1), z u := by
              unfold ssciConstraint dotQ
              calc ∑ u, ((if u ∈ barSet p q eBar.row eBar.col then (1 : ℚ) else 0) -
                    (if u ∈ shiftedColSet p q J₀ (eBar.row - 1) then 1 else 0)) * z u
                  = (dotQ (fun u => if u ∈ barSet p q eBar.row eBar.col then 1 else 0) z) -
                    dotQ (fun u => if u ∈ shiftedColSet p q J₀ (eBar.row - 1) then 1 else 0) z := by
                      unfold dotQ
                      rw [← Finset.sum_sub_distrib]
                      exact Finset.sum_congr rfl fun u _ => by ring
                _ = (∑ u ∈ barSet p q eBar.row eBar.col, z u) -
                    ∑ u ∈ shiftedColSet p q J₀ (eBar.row - 1), z u := by
                      rw [dotQ_ite_one, dotQ_ite_one]
            rw [heval, hz_bar1, hz_S0] at hz_ineq
            linarith
          have hst : relSeqStep S (P_fam r_sci) Rel = Rel := hRel_closed.2 r_sci
          rw [hstep_emp] at hst
          rcases cubeFace_nonempty hdisjJ with ⟨wb, hwb, _⟩
          rw [hRel_eq, ← hst] at hwb
          exact hwb
        obtain ⟨hpart, hFJ, hx_mem⟩ := witnessXStar_mem hpq hq hvalidJ hleJ
        have hI0_sub : fixZero (PartitioningOrbitope p q) (cubeFace J₀ J₁) ⊆ J₀ := by
          intro e he_fix
          by_contra he_not
          have hne_O : (PartitioningOrbitope p q ∩ cubeFace J₀ J₁ ∩ binaryPoints (Idx p q)).Nonempty :=
            ⟨witnessXStar p q J₀, ⟨hx_mem.1, hFJ⟩, fun u => hpart.1.1 u⟩
          by_cases hlt_a : alphaVal p q J₀ e.row < e.col
          · have he_pos := e.row_pos
            have he_le := e.row_le
            have hcr := e.col_le_row
            have hcq := e.col_le_q
            have ha_pos := alphaVal_pos p q J₀ he_pos
            have he2 : 2 ≤ e.row := by
              by_contra hlt2; have hr1 : e.row = 1 := by omega
              have ha1 : alphaVal p q J₀ 1 = 1 := rfl
              rw [hr1, ha1] at hlt_a; omega
            have hne1_of_ng : e.row ∉ gammaSet p q J₀ → alphaVal p q J₀ e.row + 2 ≤ e.col := by
              intro hng
              have hne1 : e.col ≠ alphaVal p q J₀ e.row + 1 := by
                intro heq
                have hlt_q : alphaVal p q J₀ e.row < qBound q e.row := by
                  unfold qBound; exact lt_min (lt_of_lt_of_le hlt_a hcr) (lt_of_lt_of_le hlt_a hcq)
                have hm := not_mem_gamma_mem_I0 hq he2 he_le hng hlt_q
                exact he_not (idxMem_eq_true_iff.mp (by rw [heq]; exact hm))
              omega
            let eBar : Idx p q := if hg : e.row ∈ gammaSet p q J₀ then
              ⟨e.row, alphaVal p q J₀ e.row + 1, he_pos, he_le, by omega,
                le_trans hlt_a hcr, le_trans hlt_a hcq⟩
            else
              ⟨e.row, alphaVal p q J₀ e.row + 2, he_pos, he_le, by omega,
                le_trans (hne1_of_ng hg) hcr, le_trans (hne1_of_ng hg) hcq⟩
            have heBar_row : eBar.row = e.row := by dsimp [eBar]; split_ifs <;> rfl
            have hbar_case : (eBar.row ∈ gammaSet p q J₀ ∧ eBar.col = alphaVal p q J₀ eBar.row + 1) ∨
                (eBar.row ∉ gammaSet p q J₀ ∧ eBar.col = alphaVal p q J₀ eBar.row + 2) := by
              by_cases hg : e.row ∈ gammaSet p q J₀
              · left; refine ⟨heBar_row.symm ▸ hg, ?_⟩
                dsimp [eBar]; split_ifs; rfl
              · right; refine ⟨heBar_row.symm ▸ hg, ?_⟩
                dsimp [eBar]; split_ifs; rfl
            obtain ⟨hsci, hsub_S⟩ := (remark4_shiftedCol hq J₀).2 eBar (heBar_row ▸ he2) hbar_case
            let r_sci : SSCIIdx p q := Sum.inr (Sum.inr (Sum.inr ⟨⟨eBar, shiftedColSet p q J₀ (eBar.row - 1)⟩, hsci⟩))
            have hze0 : ∀ z ∈ P_fam r_sci ∩ S ∩ Rel ∩ binaryPoints (Idx p q), z e = 0 := by
              intro z hz
              rw [← hRel_eq] at hz
              have hS0 : ∑ u ∈ shiftedColSet p q J₀ (eBar.row - 1), z u = 0 :=
                Finset.sum_eq_zero fun u hu => hz.1.2.2.1 u (hsub_S hu)
              have hineq := hz.1.1.1.2
              change dotQ (ssciConstraint p q r_sci).coeff z ≤ 0 at hineq
              have heval : dotQ (ssciConstraint p q r_sci).coeff z =
                  (∑ u ∈ barSet p q eBar.row eBar.col, z u) - ∑ u ∈ shiftedColSet p q J₀ (eBar.row - 1), z u := by
                unfold ssciConstraint dotQ
                calc ∑ u, ((if u ∈ barSet p q eBar.row eBar.col then (1 : ℚ) else 0) -
                      (if u ∈ shiftedColSet p q J₀ (eBar.row - 1) then 1 else 0)) * z u
                    = (dotQ (fun u => if u ∈ barSet p q eBar.row eBar.col then 1 else 0) z) -
                      dotQ (fun u => if u ∈ shiftedColSet p q J₀ (eBar.row - 1) then 1 else 0) z := by
                        unfold dotQ
                        rw [← Finset.sum_sub_distrib]
                        exact Finset.sum_congr rfl fun u _ => by ring
                  _ = (∑ u ∈ barSet p q eBar.row eBar.col, z u) -
                      ∑ u ∈ shiftedColSet p q J₀ (eBar.row - 1), z u := by
                        rw [dotQ_ite_one, dotQ_ite_one]
              rw [heval, hS0, sub_zero] at hineq
              have hnn : ∀ u ∈ barSet p q eBar.row eBar.col, 0 ≤ z u :=
                fun u _ => (binaryPoints_subset_Cube _ hz.2 u).1
              have hbar0 : ∑ u ∈ barSet p q eBar.row eBar.col, z u = 0 :=
                le_antisymm hineq (Finset.sum_nonneg hnn)
              have he_bar : e ∈ barSet p q eBar.row eBar.col := by
                refine mem_barSet.mpr ⟨heBar_row.symm, ?_⟩
                by_cases hg : e.row ∈ gammaSet p q J₀
                · have hcol : eBar.col = alphaVal p q J₀ e.row + 1 := by dsimp [eBar]; split_ifs; rfl
                  omega
                · have h2 := hne1_of_ng hg
                  have hcol : eBar.col = alphaVal p q J₀ e.row + 2 := by dsimp [eBar]; split_ifs; rfl
                  omega
              exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hbar0 e he_bar
            have hstep : relSeqStep S (P_fam r_sci) Rel = Rel := hRel_closed.2 r_sci
            have he_not1 : e ∉ J₁ := fun hm => by
              have h0 := mem_fixZero.mp he_fix (witnessXStar p q J₀) ⟨⟨hx_mem.1, hFJ⟩, fun u => hpart.1.1 u⟩
              have h1 := hFJ.2.2 e hm
              linarith
            have hfw_in : partFaceWitness J₁ e 1 ∈ Rel := by
              rw [← hRel_eq]; exact partFaceWitness_mem hdisjJ e he_not he_not1 (by norm_num) le_rfl
            rw [← hstep, relSeqStep] at hfw_in
            have hfix_e : e ∈ fixZero (P_fam r_sci ∩ S) Rel :=
              mem_fixZero.mpr hze0
            have hne_s : (P_fam r_sci ∩ S ∩ Rel ∩ binaryPoints (Idx p q)).Nonempty :=
              ⟨witnessXStar p q J₀, ⟨⟨(partitioningOrbitope_subset_ssci hpq r_sci hx_mem.1),
                (partitioningOrbitope_subset_QEq hpq hx_mem.1).2⟩, hRel_eq ▸ hFJ⟩, fun u => hpart.1.1 u⟩
            rw [fixFace_eq_cubeFace hne_s] at hfw_in
            have he0_val := hfw_in.2.1 e hfix_e
            simp [partFaceWitness, he_not1] at he0_val
          · have hp1 := prop1_exact_fix hpq hq hvalidJ hleJ
            have he_gam : e.row ∈ gammaSet p q J₀ := by
              by_contra hng
              rcases (hp1.1 e.row e.row_pos e.row_le hng e (mem_rowSet.mpr rfl)).mp he_fix with
                he0 | hgt
              · exact he_not he0
              · exact hlt_a hgt
            have hne_alpha : e.col ≠ alphaVal p q J₀ e.row := fun heq_c => by
              have h0 := mem_fixZero.mp he_fix (witnessXStar p q J₀)
                ⟨⟨hx_mem.1, hFJ⟩, fun u => hpart.1.1 u⟩
              have h1 : witnessXStar p q J₀ e = 1 := by
                unfold witnessXStar; simp [he_gam, heq_c]
              linarith
            have hlt_col : e.col < alphaVal p q J₀ e.row := by omega
            have hmu_le_col : muVal p q J₀ e.row ≤ e.col := by
              by_contra hlt_m
              have hms := muVal_spec hq e.row_pos e.row_le (hvalidJ.1 e.row e.row_pos e.row_le)
              have hm := hms.2.2.2.2 e.col e.col_pos (by omega)
              exact he_not (idxMem_eq_true_iff.mp hm)
            have hlt_mu : muVal p q J₀ e.row < alphaVal p q J₀ e.row :=
              lt_of_le_of_lt hmu_le_col hlt_col
            let eS : Idx p q := ⟨e.row, alphaVal p q J₀ e.row, e.row_pos, e.row_le,
              alphaVal_pos p q J₀ e.row_pos, alphaVal_le_row p q J₀ hq e.row_pos,
              alphaVal_le_q p q J₀ hq e.row_pos⟩
            let J₀' := insert eS J₀
            have hex_r : ∃ r, e.row ≤ r ∧ r ≤ p ∧ alphaVal p q J₀' r < muVal p q J₀ r := by
              by_contra hnone
              push Not at hnone
              rcases ((hp1.2.2 e.row e.row_pos e.row_le he_gam hlt_mu).2 hnone
                  e (mem_rowSet.mpr rfl)).mp he_fix with he0 | hgt
              · exact he_not he0
              · exact hlt_a hgt
            rcases hex_r with ⟨r, her, hrp, hlt_r⟩
            have hr1 : 1 ≤ r := le_trans e.row_pos her
            have hms_r := muVal_spec hq hr1 hrp (hvalidJ.1 r hr1 hrp)
            have hmu_le_r : muVal p q J₀ r ≤ r := le_trans hms_r.2.2.1 (Nat.min_le_left r q)
            have hmu_le_q : muVal p q J₀ r ≤ q := le_trans hms_r.2.2.1 (Nat.min_le_right r q)
            have hr2 : 2 ≤ r := by
              by_contra hlt2
              have hr_1 : r = 1 := by omega
              subst hr_1
              have h1 : alphaVal p q J₀' 1 = 1 := rfl
              have hqb : qBound q 1 = 1 := by unfold qBound; omega
              have hms_lt := hms_r.2.2.1
              omega
            have hvalidJ' : ValidPartFix p q J₀' J₁ := by
              refine ⟨fun i hi1 hip => ?_,
                fun u hu u' hu' hne => Finset.mem_insert_of_mem (hvalidJ.2 u hu u' hu' hne)⟩
              by_cases hie : i = e.row
              · subst hie
                have hms_e := muVal_spec hq e.row_pos e.row_le (hvalidJ.1 e.row e.row_pos e.row_le)
                let eM : Idx p q := ⟨e.row, muVal p q J₀ e.row, e.row_pos, e.row_le, hms_e.2.1,
                  le_trans hms_e.2.2.1 (Nat.min_le_left _ _),
                  le_trans hms_e.2.2.1 (Nat.min_le_right _ _)⟩
                have heM_not0 : eM ∉ J₀ := fun hm => by
                  have ht := idxMem_eq_true_iff.mpr hm
                  dsimp [eM] at ht; rw [hms_e.2.2.2.1] at ht; cases ht
                have heM_ne : eM ≠ eS := fun h => by
                  have hc := congrArg Idx.col h; dsimp [eM, eS] at hc; omega
                have heM_not' : eM ∉ J₀' := fun hm => by
                  rcases Finset.mem_insert.mp hm with h1 | h2
                  · exact heM_ne h1
                  · exact heM_not0 h2
                have hsub : J₀' ∩ rowSet p q e.row ⊆ (rowSet p q e.row).erase eM := fun u hu => by
                  rcases Finset.mem_inter.mp hu with ⟨hu0, hur⟩
                  exact Finset.mem_erase.mpr ⟨fun h => heM_not' (h ▸ hu0), hur⟩
                have hcard := Finset.card_le_card hsub
                rw [Finset.card_erase_of_mem (mem_rowSet.mpr rfl : eM ∈ rowSet p q e.row),
                  card_rowSet e.row_pos e.row_le] at hcard
                exact hcard
              · have heq : J₀' ∩ rowSet p q i = J₀ ∩ rowSet p q i := by
                  ext u
                  simp only [J₀', Finset.mem_inter, Finset.mem_insert, mem_rowSet]
                  constructor
                  · rintro ⟨rfl | hu0, rfl⟩
                    · exact False.elim (hie rfl)
                    · exact ⟨hu0, rfl⟩
                  · rintro ⟨hu0, hr⟩
                    exact ⟨Or.inr hu0, hr⟩
                rw [heq]; exact hvalidJ.1 i hi1 hip
            have hmu_eq_r : muVal p q J₀' r = muVal p q J₀ r :=
              muVal_insert_alpha_eq hq e.row_pos e.row_le (hvalidJ.1 e.row e.row_pos e.row_le)
                hlt_mu eS rfl rfl r
            have hms'_r := muVal_spec hq hr1 hrp (hvalidJ'.1 r hr1 hrp)
            have hne1_of_ng : r ∉ gammaSet p q J₀' → alphaVal p q J₀' r + 2 ≤ muVal p q J₀ r := by
              intro hng
              have hne1 : muVal p q J₀ r ≠ alphaVal p q J₀' r + 1 := by
                intro heq
                have hlt_q : alphaVal p q J₀' r < qBound q r := lt_of_lt_of_le hlt_r hms_r.2.2.1
                have hm := not_mem_gamma_mem_I0 hq hr2 hrp hng hlt_q
                rw [← heq, ← hmu_eq_r] at hm
                rw [hms'_r.2.2.2.1] at hm; cases hm
              omega
            have ha'_pos := alphaVal_pos p q J₀' hr1
            let eBar : Idx p q := if hg : r ∈ gammaSet p q J₀' then
              ⟨r, alphaVal p q J₀' r + 1, hr1, hrp, by omega,
                le_trans hlt_r hmu_le_r, le_trans hlt_r hmu_le_q⟩
            else
              ⟨r, alphaVal p q J₀' r + 2, hr1, hrp, by omega,
                le_trans (hne1_of_ng hg) hmu_le_r, le_trans (hne1_of_ng hg) hmu_le_q⟩
            have heBar_row : eBar.row = r := by dsimp [eBar]; split_ifs <;> rfl
            have hbar_case : (eBar.row ∈ gammaSet p q J₀' ∧ eBar.col = alphaVal p q J₀' eBar.row + 1) ∨
                (eBar.row ∉ gammaSet p q J₀' ∧ eBar.col = alphaVal p q J₀' eBar.row + 2) := by
              by_cases hg : r ∈ gammaSet p q J₀'
              · left; refine ⟨heBar_row.symm ▸ hg, ?_⟩
                dsimp [eBar]; split_ifs; rfl
              · right; refine ⟨heBar_row.symm ▸ hg, ?_⟩
                dsimp [eBar]; split_ifs; rfl
            obtain ⟨hsci, hsub_S⟩ := (remark4_shiftedCol hq J₀').2 eBar (heBar_row ▸ hr2) hbar_case
            let r_sci : SSCIIdx p q :=
              Sum.inr (Sum.inr (Sum.inr ⟨⟨eBar, shiftedColSet p q J₀' (eBar.row - 1)⟩, hsci⟩))
            have hze0 : ∀ z ∈ P_fam r_sci ∩ S ∩ Rel ∩ binaryPoints (Idx p q), z e = 0 := by
              intro z hz
              rw [← hRel_eq] at hz
              have hz_row_r := hz.1.1.2 r hr1 hrp
              have hsub_bar : rowSet p q r \ barSet p q eBar.row eBar.col ⊆ J₀ := by
                intro u hu
                have hu_row := (Finset.mem_sdiff.mp hu).1
                have hu_nbar := (Finset.mem_sdiff.mp hu).2
                have hu_lt : u.col < muVal p q J₀ r := by
                  have hur := mem_rowSet.mp hu_row
                  have hnc : ¬ eBar.col ≤ u.col := fun hc => hu_nbar (mem_barSet.mpr ⟨hur.trans heBar_row.symm, hc⟩)
                  by_cases hg : r ∈ gammaSet p q J₀'
                  · have hcol : eBar.col = alphaVal p q J₀' r + 1 := by dsimp [eBar]; split_ifs; rfl
                    omega
                  · have h2 := hne1_of_ng hg
                    have hcol : eBar.col = alphaVal p q J₀' r + 2 := by dsimp [eBar]; split_ifs; rfl
                    omega
                exact idxMem_eq_true_iff.mp
                  (by rw [mem_rowSet.mp hu_row]; exact hms_r.2.2.2.2 u.col u.col_pos hu_lt)
              have hbar_sub : barSet p q eBar.row eBar.col ⊆ rowSet p q r := by
                rw [heBar_row]; exact barSet_subset_rowSet p q r eBar.col
              rw [← Finset.sum_sdiff hbar_sub] at hz_row_r
              have hsdiff0 : ∑ u ∈ rowSet p q r \ barSet p q eBar.row eBar.col, z u = 0 :=
                Finset.sum_eq_zero fun u hu => hz.1.2.2.1 u (hsub_bar hu)
              have hz_bar1 : ∑ u ∈ barSet p q eBar.row eBar.col, z u = 1 := by linarith
              have hineq := hz.1.1.1.2
              change dotQ (ssciConstraint p q r_sci).coeff z ≤ 0 at hineq
              have heval : dotQ (ssciConstraint p q r_sci).coeff z =
                  (∑ u ∈ barSet p q eBar.row eBar.col, z u) -
                    ∑ u ∈ shiftedColSet p q J₀' (eBar.row - 1), z u := by
                unfold ssciConstraint dotQ
                calc ∑ u, ((if u ∈ barSet p q eBar.row eBar.col then (1 : ℚ) else 0) -
                      (if u ∈ shiftedColSet p q J₀' (eBar.row - 1) then 1 else 0)) * z u
                    = (dotQ (fun u => if u ∈ barSet p q eBar.row eBar.col then 1 else 0) z) -
                      dotQ (fun u => if u ∈ shiftedColSet p q J₀' (eBar.row - 1) then 1 else 0) z := by
                        unfold dotQ
                        rw [← Finset.sum_sub_distrib]
                        exact Finset.sum_congr rfl fun u _ => by ring
                  _ = (∑ u ∈ barSet p q eBar.row eBar.col, z u) -
                      ∑ u ∈ shiftedColSet p q J₀' (eBar.row - 1), z u := by
                        rw [dotQ_ite_one, dotQ_ite_one]
              have hS_ge1 : 1 ≤ ∑ u ∈ shiftedColSet p q J₀' (eBar.row - 1), z u := by linarith
              have heS_in_S : eS ∈ shiftedColSet p q J₀' (eBar.row - 1) := by
                by_contra hnot_in
                have hS_sub : shiftedColSet p q J₀' (eBar.row - 1) ⊆ J₀ := by
                  intro u hu
                  rcases Finset.mem_insert.mp (hsub_S hu) with rfl | hu0
                  · exact False.elim (hnot_in hu)
                  · exact hu0
                have hS0 : ∑ u ∈ shiftedColSet p q J₀' (eBar.row - 1), z u = 0 :=
                  Finset.sum_eq_zero fun u hu => hz.1.2.2.1 u (hS_sub hu)
                linarith
              have hS_erase0 : ∑ u ∈ (shiftedColSet p q J₀' (eBar.row - 1)).erase eS, z u = 0 := by
                refine Finset.sum_eq_zero fun u hu => ?_
                rw [Finset.mem_erase] at hu
                rcases Finset.mem_insert.mp (hsub_S hu.2) with h_eq | hu0
                · exact False.elim (hu.1 h_eq)
                · exact hz.1.2.2.1 u hu0
              rw [← Finset.add_sum_erase _ _ heS_in_S, hS_erase0, add_zero] at hS_ge1
              have hzeS1 : z eS = 1 :=
                le_antisymm (binaryPoints_subset_Cube _ hz.2 eS).2 hS_ge1
              have hz_row_e := hz.1.1.2 e.row e.row_pos e.row_le
              have heS_row : eS ∈ rowSet p q e.row := mem_rowSet.mpr rfl
              have he_row_m : e ∈ rowSet p q e.row := mem_rowSet.mpr rfl
              have he_ne_eS : e ≠ eS := fun h => by
                have hc := congrArg Idx.col h; dsimp [eS] at hc; omega
              rw [← Finset.add_sum_erase _ _ heS_row, hzeS1] at hz_row_e
              have hrest0 : ∑ u ∈ (rowSet p q e.row).erase eS, z u = 0 := by linarith
              have hnn_e : ∀ u ∈ (rowSet p q e.row).erase eS, 0 ≤ z u :=
                fun u _ => (binaryPoints_subset_Cube _ hz.2 u).1
              exact (Finset.sum_eq_zero_iff_of_nonneg hnn_e).mp hrest0 e
                (Finset.mem_erase.mpr ⟨he_ne_eS, he_row_m⟩)
            have hstep : relSeqStep S (P_fam r_sci) Rel = Rel := hRel_closed.2 r_sci
            have he_not1 : e ∉ J₁ := fun hm => by
              have h0 := mem_fixZero.mp he_fix (witnessXStar p q J₀)
                ⟨⟨hx_mem.1, hFJ⟩, fun u => hpart.1.1 u⟩
              have h1 := hFJ.2.2 e hm
              linarith
            have hfw_in : partFaceWitness J₁ e 1 ∈ Rel := by
              rw [← hRel_eq]; exact partFaceWitness_mem hdisjJ e he_not he_not1 (by norm_num) le_rfl
            rw [← hstep, relSeqStep] at hfw_in
            have hfix_e : e ∈ fixZero (P_fam r_sci ∩ S) Rel :=
              mem_fixZero.mpr hze0
            have hne_s : (P_fam r_sci ∩ S ∩ Rel ∩ binaryPoints (Idx p q)).Nonempty :=
              ⟨witnessXStar p q J₀, ⟨⟨(partitioningOrbitope_subset_ssci hpq r_sci hx_mem.1),
                (partitioningOrbitope_subset_QEq hpq hx_mem.1).2⟩, hRel_eq ▸ hFJ⟩,
                fun u => hpart.1.1 u⟩
            rw [fixFace_eq_cubeFace hne_s] at hfw_in
            have he0_val := hfw_in.2.1 e hfix_e
            simp [partFaceWitness, he_not1] at he0_val
        have hI1_sub : fixOne (PartitioningOrbitope p q) (cubeFace J₀ J₁) ⊆ J₁ := by
          intro e he1
          by_contra he_not1
          have hne_O : (PartitioningOrbitope p q ∩ cubeFace J₀ J₁ ∩ binaryPoints (Idx p q)).Nonempty :=
            ⟨witnessXStar p q J₀, ⟨hx_mem.1, hFJ⟩, fun u => hpart.1.1 u⟩
          have he_not0 : e ∉ J₀ := fun hm => by
            have h0 := hFJ.2.1 e hm
            have h1 := mem_fixOne.mp he1 (witnessXStar p q J₀)
              ⟨⟨hx_mem.1, hFJ⟩, fun u => hpart.1.1 u⟩
            linarith
          have hall0 : ∀ e' ∈ rowSet p q e.row, e' ≠ e → e' ∈ J₀ := fun e' he' hne' =>
            hI0_sub ((fixOne_mem_iff_row_setminus hne_O e).mp he1 e' he' hne')
          let r_row : SSCIIdx p q :=
            Sum.inr (Sum.inl ⟨e.row - 1, by have := e.row_pos; have := e.row_le; omega⟩)
          have hze1 : ∀ z ∈ P_fam r_row ∩ S ∩ Rel ∩ binaryPoints (Idx p q), z e = 1 := by
            intro z hz
            rw [← hRel_eq] at hz
            have hz_row := hz.1.1.2 e.row e.row_pos e.row_le
            have he_mem : e ∈ rowSet p q e.row := mem_rowSet.mpr rfl
            rw [← Finset.add_sum_erase _ _ he_mem] at hz_row
            have hrest0 : ∑ e' ∈ (rowSet p q e.row).erase e, z e' = 0 := by
              refine Finset.sum_eq_zero fun e' he' => ?_
              rw [Finset.mem_erase] at he'
              exact hz.1.2.2.1 e' (hall0 e' he'.2 he'.1)
            linarith
          have hstep : relSeqStep S (P_fam r_row) Rel = Rel := hRel_closed.2 r_row
          have hfw_in : partFaceWitness J₁ e 0 ∈ Rel := by
            rw [← hRel_eq]; exact partFaceWitness_mem hdisjJ e he_not0 he_not1 le_rfl (by norm_num)
          rw [← hstep, relSeqStep] at hfw_in
          have hfix_e : e ∈ fixOne (P_fam r_row ∩ S) Rel :=
            mem_fixOne.mpr hze1
          have hne_s : (P_fam r_row ∩ S ∩ Rel ∩ binaryPoints (Idx p q)).Nonempty :=
            ⟨witnessXStar p q J₀, ⟨⟨(partitioningOrbitope_subset_ssci hpq r_row hx_mem.1),
              (partitioningOrbitope_subset_QEq hpq hx_mem.1).2⟩, hRel_eq ▸ hFJ⟩,
              fun u => hpart.1.1 u⟩
          rw [fixFace_eq_cubeFace hne_s] at hfw_in
          have he1_val := hfw_in.2.2 e hfix_e
          simp [partFaceWitness, he_not1] at he1_val
        have hRel_eq_fix : Rel ⊆ FixFace (PartitioningOrbitope p q) (cubeFace J₀ J₁) := by
          have hne_O : (PartitioningOrbitope p q ∩ cubeFace J₀ J₁ ∩ binaryPoints (Idx p q)).Nonempty :=
            ⟨witnessXStar p q J₀, ⟨hx_mem.1, hFJ⟩, fun u => hpart.1.1 u⟩
          rw [fixFace_eq_cubeFace hne_O, ← hRel_eq]
          exact (cubeFace_subset_iff hdisjJ).mpr ⟨hI0_sub, hI1_sub⟩
        rw [← hRel_eq] at hRel_sub
        exact Set.Subset.trans hRel_eq_fix (fixFace_mono Set.Subset.rfl hRel_sub)
      · rw [Set.not_nonempty_iff_eq_empty] at hRel_ne
        rcases hRel_closed.1 with hemp | ⟨J₀, J₁, hdisjJ, hRel_eq⟩
        · exact hemp ▸ Set.empty_subset _
        · exfalso; obtain ⟨w, hw, hwb⟩ := cubeFace_nonempty hdisjJ
          rw [← hRel_eq] at hw
          have hm : w ∈ Rel ∩ binaryPoints (Idx p q) := ⟨hw, hwb⟩
          rw [hRel_ne] at hm; exact hm
  · exact fixFace_subset_relSeqFix hF (fun _ hx => (partitioningOrbitope_subset_QEq hpq hx).2)
      (partitioningOrbitope_subset_ssci hpq)

section Theorem3Part1Separations

private def f1I0 : Finset (Idx 5 4) :=
  {⟨3, 2, by omega, by omega, by omega, by omega, by omega⟩,
   ⟨5, 1, by omega, by omega, by omega, by omega, by omega⟩,
   ⟨5, 2, by omega, by omega, by omega, by omega, by omega⟩,
   ⟨5, 3, by omega, by omega, by omega, by omega, by omega⟩}

private def f1I1 : Finset (Idx 5 4) :=
  {⟨1, 1, by omega, by omega, by omega, by omega, by omega⟩,
   ⟨5, 4, by omega, by omega, by omega, by omega, by omega⟩}

private lemma f1_disj : Disjoint f1I0 f1I1 := by decide

private def f2I0 : Finset (Idx 4 4) :=
  {⟨3, 2, by omega, by omega, by omega, by omega, by omega⟩,
   ⟨4, 1, by omega, by omega, by omega, by omega, by omega⟩,
   ⟨4, 2, by omega, by omega, by omega, by omega, by omega⟩}

private def f2I1 : Finset (Idx 4 4) :=
  {⟨1, 1, by omega, by omega, by omega, by omega, by omega⟩}

private lemma f2_disj : Disjoint f2I0 f2I1 := by decide

private def mkRowVec {p q : ℕ} (rowCol : ℕ → ℕ) (e : Idx p q) : ℚ :=
  if e.col = rowCol e.row then 1 else 0

private lemma mkRowVec_bin {p q : ℕ} (rowCol : ℕ → ℕ) :
    mkRowVec (p := p) (q := q) rowCol ∈ binaryPoints (Idx p q) := by
  intro e; unfold mkRowVec; split_ifs <;> simp

private lemma mkRowVec_rowSum {p q : ℕ} (_hq : 1 ≤ q) (rowCol : ℕ → ℕ)
    (hcol : ∀ i, 1 ≤ i → i ≤ p → 1 ≤ rowCol i ∧ rowCol i ≤ qBound q i)
    (i : ℕ) (hi1 : 1 ≤ i) (hip : i ≤ p) :
    ∑ u ∈ rowSet p q i, mkRowVec (p := p) (q := q) rowCol u = 1 := by
  have hc := hcol i hi1 hip
  let u0 : Idx p q := ⟨i, rowCol i, hi1, hip, hc.1,
    le_trans hc.2 (Nat.min_le_left i q), le_trans hc.2 (Nat.min_le_right i q)⟩
  have hu0 : u0 ∈ rowSet p q i := mem_rowSet.mpr rfl
  rw [← Finset.add_sum_erase _ _ hu0]
  have h1 : mkRowVec (p := p) (q := q) rowCol u0 = 1 := by simp [mkRowVec, u0]
  have h0 : ∑ u ∈ (rowSet p q i).erase u0, mkRowVec (p := p) (q := q) rowCol u = 0 := by
    refine Finset.sum_eq_zero fun u hu => ?_
    rw [Finset.mem_erase] at hu
    have hur := mem_rowSet.mp hu.2
    have hne : u.col ≠ rowCol i := fun h => hu.1 (Idx.ext hur h)
    unfold mkRowVec; rw [hur]; simp [hne]
  linarith

private lemma mkRowVec_partAff {p q : ℕ} (hq : 1 ≤ q) (rowCol : ℕ → ℕ)
    (hcol : ∀ i, 1 ≤ i → i ≤ p → 1 ≤ rowCol i ∧ rowCol i ≤ qBound q i) :
    mkRowVec (p := p) (q := q) rowCol ∈ partAffSubspace p q :=
  mkRowVec_rowSum hq rowCol hcol

private lemma mkRowVec_isPart {p q : ℕ} (hq : 1 ≤ q) (rowCol : ℕ → ℕ)
    (hcol : ∀ i, 1 ≤ i → i ≤ p → 1 ≤ rowCol i ∧ rowCol i ≤ qBound q i)
    (hprev : ∀ i, 1 ≤ i → i ≤ p → 2 ≤ rowCol i → ∃ i', 1 ≤ i' ∧ i' < i ∧ rowCol i' = rowCol i - 1) :
    IsPartitioningMatrix p q (mkRowVec (p := p) (q := q) rowCol) := by
  refine ⟨(isPackingMatrix_iff_prevCol _).mpr ⟨fun u => mkRowVec_bin rowCol u, fun i => ?_, ?_⟩,
    mkRowVec_rowSum hq rowCol hcol⟩
  · by_cases hi : 1 ≤ i ∧ i ≤ p
    · exact le_of_eq (mkRowVec_rowSum hq rowCol hcol i hi.1 hi.2)
    · have hemp : rowSet p q i = ∅ := by
        ext u; simp only [mem_rowSet, Finset.notMem_empty, iff_false]
        intro hr; exact hi ⟨hr ▸ u.row_pos, hr ▸ u.row_le⟩
      simp [hemp]
  · intro u hc2 hu1
    have hu_eq : u.col = rowCol u.row := by
      unfold mkRowVec at hu1; split_ifs at hu1 with h <;> first | exact h | norm_num at hu1
    obtain ⟨i', hi'1, hi'lt, hi'c⟩ := hprev u.row u.row_pos u.row_le (hu_eq ▸ hc2)
    have hc' := hcol i' hi'1 (le_trans (le_of_lt hi'lt) u.row_le)
    let u' : Idx p q := ⟨i', rowCol i', hi'1, le_trans (le_of_lt hi'lt) u.row_le, hc'.1,
      le_trans hc'.2 (Nat.min_le_left i' q), le_trans hc'.2 (Nat.min_le_right i' q)⟩
    exact ⟨u', by dsimp [u']; omega, by dsimp [u']; exact hi'lt, by simp [mkRowVec, u']⟩

private lemma mkRowVec_partOrb {p q : ℕ} (hq : 1 ≤ q) (rowCol : ℕ → ℕ)
    (hcol : ∀ i, 1 ≤ i → i ≤ p → 1 ≤ rowCol i ∧ rowCol i ≤ qBound q i)
    (hprev : ∀ i, 1 ≤ i → i ≤ p → 2 ≤ rowCol i → ∃ i', 1 ≤ i' ∧ i' < i ∧ rowCol i' = rowCol i - 1) :
    mkRowVec (p := p) (q := q) rowCol ∈ PartitioningOrbitope p q :=
  subset_convexHull ℚ _ (mkRowVec_isPart hq rowCol hcol hprev)

private lemma mkRowVec_f1_mem {rowCol : ℕ → ℕ}
    (hr1 : rowCol 1 = 1) (hr3 : rowCol 3 ≠ 2) (hr5 : rowCol 5 = 4) :
    mkRowVec (p := 5) (q := 4) rowCol ∈ cubeFace f1I0 f1I1 := by
  refine ⟨fun u => ?_, fun u hu => ?_, fun u hu => ?_⟩
  · have := mkRowVec_bin (p := 5) (q := 4) rowCol u
    rcases this with h | h <;> simp [h]
  · have hu_cases : u = ⟨3, 2, by omega, by omega, by omega, by omega, by omega⟩ ∨
        u = ⟨5, 1, by omega, by omega, by omega, by omega, by omega⟩ ∨
        u = ⟨5, 2, by omega, by omega, by omega, by omega, by omega⟩ ∨
        u = ⟨5, 3, by omega, by omega, by omega, by omega, by omega⟩ := by
      simpa [f1I0] using hu
    unfold mkRowVec
    rcases hu_cases with rfl | rfl | rfl | rfl <;> split_ifs with h <;>
      first | rfl | (exfalso; simp_all)
  · have hu_cases : u = ⟨1, 1, by omega, by omega, by omega, by omega, by omega⟩ ∨
        u = ⟨5, 4, by omega, by omega, by omega, by omega, by omega⟩ := by
      simpa [f1I1] using hu
    unfold mkRowVec
    rcases hu_cases with rfl | rfl <;> split_ifs with h <;>
      first | rfl | (exfalso; simp_all)

private def f1RC (c2 c3 c4 : ℕ) (i : ℕ) : ℕ :=
  if i = 1 then 1 else if i = 2 then c2 else if i = 3 then c3 else if i = 4 then c4 else 4

private lemma f1RC_1 (c2 c3 c4 : ℕ) : f1RC c2 c3 c4 1 = 1 := rfl
private lemma f1RC_2 (c2 c3 c4 : ℕ) : f1RC c2 c3 c4 2 = c2 := rfl
private lemma f1RC_3 (c2 c3 c4 : ℕ) : f1RC c2 c3 c4 3 = c3 := rfl
private lemma f1RC_4 (c2 c3 c4 : ℕ) : f1RC c2 c3 c4 4 = c4 := rfl
private lemma f1RC_5 (c2 c3 c4 : ℕ) : f1RC c2 c3 c4 5 = 4 := rfl

private lemma f1RC_bounds (c2 c3 c4 : ℕ) (h2 : 1 ≤ c2 ∧ c2 ≤ 2) (h3 : 1 ≤ c3 ∧ c3 ≤ 3)
    (h4 : 1 ≤ c4 ∧ c4 ≤ 4) : ∀ i, 1 ≤ i → i ≤ 5 → 1 ≤ f1RC c2 c3 c4 i ∧ f1RC c2 c3 c4 i ≤ qBound 4 i := by
  intro i hi1 hip
  interval_cases i <;> simp [f1RC, qBound] <;> omega

private lemma f1_relSeqFix_sci_eq :
    RelSeqFix (partAffSubspace 5 4) (fun r => singleConstraintPolytope (sciConstraint 5 4 r))
      (cubeFace f1I0 f1I1) = cubeFace f1I0 f1I1 := by
  refine relSeqFix_eq_self_of_all_fixed (isCubeFace_cubeFace f1_disj) fun r => ?_
  apply Set.Subset.antisymm (fixFace_subset _ (isCubeFace_cubeFace f1_disj))
  let v1 := mkRowVec (p := 5) (q := 4) (f1RC 2 3 1)
  let v2 := mkRowVec (p := 5) (q := 4) (f1RC 2 1 3)
  let v3 := mkRowVec (p := 5) (q := 4) (f1RC 2 3 2)
  let v4 := mkRowVec (p := 5) (q := 4) (f1RC 2 3 4)
  have hv1P : v1 ∈ PartitioningOrbitope 5 4 := by
    refine mkRowVec_partOrb (by omega) _ (f1RC_bounds 2 3 1 (by omega) (by omega) (by omega))
      fun i hi1 hip hc2 => ?_
    interval_cases i <;>
      simp only [f1RC_1, f1RC_2, f1RC_3, f1RC_4, f1RC_5] at hc2 ⊢ <;>
      first
        | omega
        | exact ⟨1, by omega, by omega, rfl⟩
        | exact ⟨2, by omega, by omega, rfl⟩
        | exact ⟨3, by omega, by omega, rfl⟩
  have hv2P : v2 ∈ PartitioningOrbitope 5 4 := by
    refine mkRowVec_partOrb (by omega) _ (f1RC_bounds 2 1 3 (by omega) (by omega) (by omega))
      fun i hi1 hip hc2 => ?_
    interval_cases i <;>
      simp only [f1RC_1, f1RC_2, f1RC_3, f1RC_4, f1RC_5] at hc2 ⊢ <;>
      first
        | omega
        | exact ⟨1, by omega, by omega, rfl⟩
        | exact ⟨2, by omega, by omega, rfl⟩
        | exact ⟨3, by omega, by omega, rfl⟩
        | exact ⟨4, by omega, by omega, rfl⟩
  have hv3P : v3 ∈ PartitioningOrbitope 5 4 := by
    refine mkRowVec_partOrb (by omega) _ (f1RC_bounds 2 3 2 (by omega) (by omega) (by omega))
      fun i hi1 hip hc2 => ?_
    interval_cases i <;>
      simp only [f1RC_1, f1RC_2, f1RC_3, f1RC_4, f1RC_5] at hc2 ⊢ <;>
      first
        | omega
        | exact ⟨1, by omega, by omega, rfl⟩
        | exact ⟨2, by omega, by omega, rfl⟩
        | exact ⟨3, by omega, by omega, rfl⟩
  have hv4P : v4 ∈ PartitioningOrbitope 5 4 := by
    refine mkRowVec_partOrb (by omega) _ (f1RC_bounds 2 3 4 (by omega) (by omega) (by omega))
      fun i hi1 hip hc2 => ?_
    interval_cases i <;>
      simp only [f1RC_1, f1RC_2, f1RC_3, f1RC_4, f1RC_5] at hc2 ⊢ <;>
      first
        | omega
        | exact ⟨1, by omega, by omega, rfl⟩
        | exact ⟨2, by omega, by omega, rfl⟩
        | exact ⟨3, by omega, by omega, rfl⟩
  have hv1F : v1 ∈ cubeFace f1I0 f1I1 := mkRowVec_f1_mem rfl (by decide) rfl
  have hv2F : v2 ∈ cubeFace f1I0 f1I1 := mkRowVec_f1_mem rfl (by decide) rfl
  have hv3F : v3 ∈ cubeFace f1I0 f1I1 := mkRowVec_f1_mem rfl (by decide) rfl
  have hv4F : v4 ∈ cubeFace f1I0 f1I1 := mkRowVec_f1_mem rfl (by decide) rfl
  have memOfPart : ∀ {v}, v ∈ PartitioningOrbitope 5 4 → v ∈ cubeFace f1I0 f1I1 →
      v ∈ binaryPoints (Idx 5 4) →
      v ∈ singleConstraintPolytope (sciConstraint 5 4 r) ∩ partAffSubspace 5 4 ∩
        cubeFace f1I0 f1I1 ∩ binaryPoints (Idx 5 4) := fun hvP hvF hvb =>
    ⟨⟨⟨partitioningOrbitope_subset_sci (by omega) r hvP,
      (partitioningOrbitope_subset_QEq (by omega) hvP).2⟩, hvF⟩, hvb⟩
  have hv1S := memOfPart hv1P hv1F (mkRowVec_bin _)
  have hv2S := memOfPart hv2P hv2F (mkRowVec_bin _)
  have hv3S := memOfPart hv3P hv3F (mkRowVec_bin _)
  have hv4S := memOfPart hv4P hv4F (mkRowVec_bin _)
  let e33 : Idx 5 4 := ⟨3, 3, by omega, by omega, by omega, by omega, by omega⟩
  let use112 : Bool := match r with
    | Sum.inr (Sum.inr (Sum.inr ⟨eR, _⟩)) => decide (eR = e33)
    | _ => false
  let w5 := if use112 then mkRowVec (p := 5) (q := 4) (f1RC 1 1 2)
    else mkRowVec (p := 5) (q := 4) (f1RC 1 3 2)
  have hw5F : w5 ∈ cubeFace f1I0 f1I1 := by
    dsimp [w5]; split_ifs
    · exact mkRowVec_f1_mem rfl (by decide) rfl
    · exact mkRowVec_f1_mem rfl (by decide) rfl
  have hw5_bin : w5 ∈ binaryPoints (Idx 5 4) := by
    dsimp [w5]; split_ifs <;> exact mkRowVec_bin _
  have hw5_aff : w5 ∈ partAffSubspace 5 4 := by
    dsimp [w5]; split_ifs
    · exact mkRowVec_partAff (by omega) _ (f1RC_bounds 1 1 2 (by omega) (by omega) (by omega))
    · exact mkRowVec_partAff (by omega) _ (f1RC_bounds 1 3 2 (by omega) (by omega) (by omega))
  have hw5P : w5 ∈ singleConstraintPolytope (sciConstraint 5 4 r) := by
    refine ⟨binaryPoints_subset_Cube _ hw5_bin, ?_⟩
    rcases r with e | i | i | ⟨eR, hc2⟩
    · unfold sciConstraint dotQ
      have hsum : ∑ u : Idx 5 4, (if u = e then (-1 : ℚ) else 0) * w5 u = -w5 e := by
        rw [Finset.sum_eq_single e]
        · simp
        · intro u _ hne; simp [hne]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      have hnn : 0 ≤ w5 e := (binaryPoints_subset_Cube _ hw5_bin e).1
      linarith
    · unfold sciConstraint; rw [dotQ_ite_one]
      have hsum : ∑ u ∈ rowSet 5 4 (i.val + 1), w5 u = 1 := hw5_aff (i.val + 1) (by omega) i.isLt
      linarith
    · unfold sciConstraint dotQ
      have heq : ∑ u : Idx 5 4, (if u ∈ rowSet 5 4 (i.val + 1) then (-1 : ℚ) else 0) * w5 u =
          - ∑ u ∈ rowSet 5 4 (i.val + 1), w5 u := by
        calc ∑ u : Idx 5 4, (if u ∈ rowSet 5 4 (i.val + 1) then (-1 : ℚ) else 0) * w5 u
            = - ∑ u : Idx 5 4, (if u ∈ rowSet 5 4 (i.val + 1) then (1 : ℚ) else 0) * w5 u := by
              rw [← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
          _ = - ∑ u ∈ rowSet 5 4 (i.val + 1), w5 u := by
              congr 1; exact dotQ_ite_one (rowSet 5 4 (i.val + 1)) w5
      have hsum : ∑ u ∈ rowSet 5 4 (i.val + 1), w5 u = 1 := hw5_aff (i.val + 1) (by omega) i.isLt
      linarith
    · unfold sciConstraint dotQ
      have heval : ∑ u : Idx 5 4, ((if u ∈ barSet 5 4 eR.row eR.col then (1 : ℚ) else 0) -
            (if u ∈ colSet 5 4 (eR.row - 1) (eR.col - 1) then 1 else 0)) * w5 u =
          (∑ u ∈ barSet 5 4 eR.row eR.col, w5 u) -
            ∑ u ∈ colSet 5 4 (eR.row - 1) (eR.col - 1), w5 u := by
        have h1 := dotQ_ite_one (barSet 5 4 eR.row eR.col) w5
        have h2 := dotQ_ite_one (colSet 5 4 (eR.row - 1) (eR.col - 1)) w5
        unfold dotQ at h1 h2
        rw [← h1, ← h2, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun u _ => by ring
      rw [heval, sub_nonpos]
      have hbar_le1 : ∑ u ∈ barSet 5 4 eR.row eR.col, w5 u ≤ 1 := by
        calc ∑ u ∈ barSet 5 4 eR.row eR.col, w5 u
            ≤ ∑ u ∈ rowSet 5 4 eR.row, w5 u := Finset.sum_le_sum_of_subset_of_nonneg
              (barSet_subset_rowSet 5 4 eR.row eR.col) fun u _ _ =>
                (binaryPoints_subset_Cube _ hw5_bin u).1
          _ = 1 := hw5_aff eR.row eR.row_pos eR.row_le
      have hnn_w : ∀ u : Idx 5 4, 0 ≤ w5 u := fun u => (binaryPoints_subset_Cube _ hw5_bin u).1
      have hr : eR.row ≤ 5 := eR.row_le
      have hcr : eR.col ≤ eR.row := eR.col_le_row
      have hcq : eR.col ≤ 4 := eR.col_le_q
      by_cases heq33 : eR = e33
      · subst heq33
        dsimp only [e33]
        have hu112 : use112 = true := by simp [use112]
        have hbar0 : ∑ u ∈ barSet 5 4 3 3, w5 u = 0 := by
          refine Finset.sum_eq_zero fun u hu => ?_
          rcases mem_barSet.mp hu with ⟨hur, huc⟩
          have hule : u.col ≤ 3 := le_trans u.col_le_row (by omega)
          have huc3 : u.col = 3 := by omega
          dsimp [w5]; rw [hu112]; simp [mkRowVec, f1RC, hur, huc3]
        have hcol_nn : 0 ≤ ∑ u ∈ colSet 5 4 2 2, w5 u := Finset.sum_nonneg fun u _ => hnn_w u
        linarith
      · have hne33 : decide (eR = e33) = false := decide_eq_false heq33
        have hu132 : use112 = false := by dsimp [use112]; exact hne33
        have hw5_eq : w5 = mkRowVec (p := 5) (q := 4) (f1RC 1 3 2) := by
          dsimp [w5]; rw [hu132]; rfl
        have hr_cases : eR.row = 2 ∨ eR.row = 3 ∨ eR.row = 4 ∨ eR.row = 5 := by
          have hr1 := eR.row_pos; omega
        have hc_cases : eR.col = 2 ∨ eR.col = 3 ∨ eR.col = 4 := by omega
        have hbar0_of : (∀ u ∈ barSet 5 4 eR.row eR.col, w5 u = 0) →
            ∑ u ∈ barSet 5 4 eR.row eR.col, w5 u ≤
              ∑ u ∈ colSet 5 4 (eR.row - 1) (eR.col - 1), w5 u := fun hb => by
          rw [Finset.sum_eq_zero hb]
          exact Finset.sum_nonneg fun u _ => hnn_w u
        have hcol_of : ∀ (v : Idx 5 4), v ∈ colSet 5 4 (eR.row - 1) (eR.col - 1) → w5 v = 1 →
            ∑ u ∈ barSet 5 4 eR.row eR.col, w5 u ≤
              ∑ u ∈ colSet 5 4 (eR.row - 1) (eR.col - 1), w5 u := fun v hv hv1 =>
          le_trans hbar_le1 (hv1 ▸ Finset.single_le_sum (fun u _ => hnn_w u) hv)
        rcases hr_cases with hr_eq | hr_eq | hr_eq | hr_eq <;>
          rcases hc_cases with hc_eq | hc_eq | hc_eq
        all_goals first
          | omega
          | exact False.elim (heq33 (Idx.ext hr_eq hc_eq))
          | (apply hbar0_of; intro u hu; rcases mem_barSet.mp hu with ⟨hur, huc⟩
             rw [hr_eq] at hur
             have hucr := u.col_le_row; have hucq := u.col_le_q
             rw [hw5_eq]; unfold mkRowVec; split_ifs with heq
             · rw [hur, f1RC] at heq; norm_num at heq; omega
             · rfl)
          | (refine hcol_of ⟨1, 1, by omega, by omega, by omega, by omega, by omega⟩ ?_ ?_
             · rw [mem_colSet, hr_eq, hc_eq]; dsimp; constructor <;> omega
             · rw [hw5_eq]; simp [mkRowVec, f1RC_1])
          | (refine hcol_of ⟨4, 2, by omega, by omega, by omega, by omega, by omega⟩ ?_ ?_
             · rw [mem_colSet, hr_eq, hc_eq]; dsimp; constructor <;> omega
             · rw [hw5_eq]; simp [mkRowVec, f1RC_4])
          | (refine hcol_of ⟨3, 3, by omega, by omega, by omega, by omega, by omega⟩ ?_ ?_
             · rw [mem_colSet, hr_eq, hc_eq]; dsimp; constructor <;> omega
             · rw [hw5_eq]; simp [mkRowVec, f1RC_3])
  have hw5S : w5 ∈ singleConstraintPolytope (sciConstraint 5 4 r) ∩ partAffSubspace 5 4 ∩
      cubeFace f1I0 f1I1 ∩ binaryPoints (Idx 5 4) := ⟨⟨⟨hw5P, hw5_aff⟩, hw5F⟩, hw5_bin⟩
  rw [fixFace_eq_cubeFace ⟨v1, hv1S⟩, cubeFace_subset_iff f1_disj]
  constructor
  · intro u hu
    rw [mem_fixZero] at hu
    by_contra hnot
    have hr := u.row_le; have hp := u.row_pos; have hcr := u.col_le_row; have hcq := u.col_le_q
    rcases u with ⟨ur, uc, hp', hr', hcp', hcr', hcq'⟩
    interval_cases ur <;> interval_cases uc
    all_goals first
      | omega
      | (apply hnot; simp [f1I0]; done)
      | (have h0 := hu v1 hv1S; simp only [v1, mkRowVec] at h0; rw [f1RC] at h0; norm_num at h0; done)
      | (have h0 := hu v2 hv2S; simp only [v2, mkRowVec] at h0; rw [f1RC] at h0; norm_num at h0; done)
      | (have h0 := hu v3 hv3S; simp only [v3, mkRowVec] at h0; rw [f1RC] at h0; norm_num at h0; done)
      | (have h0 := hu v4 hv4S; simp only [v4, mkRowVec] at h0; rw [f1RC] at h0; norm_num at h0; done)
      | (have h0 := hu w5 hw5S; dsimp [w5] at h0;
         split_ifs at h0 <;> (simp only [mkRowVec] at h0; rw [f1RC] at h0; norm_num at h0))
  · intro u hu
    rw [mem_fixOne] at hu
    by_contra hnot
    have hr := u.row_le; have hp := u.row_pos; have hcr := u.col_le_row; have hcq := u.col_le_q
    rcases u with ⟨ur, uc, hp', hr', hcp', hcr', hcq'⟩
    interval_cases ur <;> interval_cases uc
    all_goals first
      | omega
      | (apply hnot; simp [f1I1]; done)
      | (have h1 := hu v1 hv1S; simp only [v1, mkRowVec] at h1; rw [f1RC] at h1; norm_num at h1; done)
      | (have h1 := hu v2 hv2S; simp only [v2, mkRowVec] at h1; rw [f1RC] at h1; norm_num at h1; done)
      | (have h1 := hu v3 hv3S; simp only [v3, mkRowVec] at h1; rw [f1RC] at h1; norm_num at h1; done)
      | (have h1 := hu v4 hv4S; simp only [v4, mkRowVec] at h1; rw [f1RC] at h1; norm_num at h1; done)
      | (have h1 := hu w5 hw5S; dsimp [w5] at h1;
         split_ifs at h1 <;> (simp only [mkRowVec] at h1; rw [f1RC] at h1; norm_num at h1))

private lemma f1_fixFace_ne :
    FixFace (PartitioningOrbitope 5 4) (cubeFace f1I0 f1I1) ≠ cubeFace f1I0 f1I1 := by
  let e22 : Idx 5 4 := ⟨2, 2, by omega, by omega, by omega, by omega, by omega⟩
  let e54 : Idx 5 4 := ⟨5, 4, by omega, by omega, by omega, by omega, by omega⟩
  have he22_not0 : e22 ∉ f1I0 := by dsimp [e22]; decide
  have he22_not1 : e22 ∉ f1I1 := by dsimp [e22]; decide
  have he22_one : e22 ∈ fixOne (PartitioningOrbitope 5 4) (cubeFace f1I0 f1I1) := by
    rw [mem_fixOne]
    intro x hx
    have hxP := (partitioningOrbitope_binary_eq 5 4).subset ⟨hx.1.1, hx.2⟩
    have hx54 : x e54 = 1 := hx.1.2.2.2 e54 (by dsimp [e54]; decide)
    obtain ⟨u1, hu1c, hu1r, hu1_1⟩ :=
      ((isPackingMatrix_iff_prevCol x).mp hxP.1).2.2 e54 (by dsimp [e54]; decide) hx54
    have he54r : e54.row = 5 := rfl
    have he54c : e54.col = 4 := rfl
    have hu1_c2 : 2 ≤ u1.col := by rw [hu1c]; omega
    obtain ⟨u2, hu2c, hu2r, hu2_1⟩ :=
      ((isPackingMatrix_iff_prevCol x).mp hxP.1).2.2 u1 hu1_c2 hu1_1
    have hu2_r2 : u2.row ≥ 2 := by have := u2.col_le_row; omega
    have hu1_r5 : u1.row < 5 := by omega
    have hu2_c2 : u2.col = 2 := by rw [hu2c, hu1c]; omega
    have hu2_le3 : u2.row ≤ 3 := by omega
    rcases eq_or_lt_of_le hu2_le3 with hu2_3 | hu2_lt3
    · exfalso
      have heq32 : u2 = ⟨3, 2, by omega, by omega, by omega, by omega, by omega⟩ :=
        Idx.ext hu2_3 hu2_c2
      have hz0 : x u2 = 0 := hx.1.2.2.1 u2 (heq32 ▸ by simp [f1I0])
      linarith
    · have heq22 : u2 = e22 := Idx.ext (by dsimp [e22]; omega) (by dsimp [e22]; exact hu2_c2)
      exact heq22 ▸ hu2_1
  intro heq
  let w := partFaceWitness f1I1 e22 0
  have hwF : w ∈ cubeFace f1I0 f1I1 :=
    partFaceWitness_mem f1_disj e22 he22_not0 he22_not1 le_rfl (by norm_num)
  have hw_bin : w ∈ binaryPoints (Idx 5 4) := partFaceWitness_binary f1I1 e22 (Or.inl rfl)
  rw [← heq] at hwF
  have h1 := mem_fixOne.mp he22_one
  have hv1 : PartitioningOrbitope 5 4 ∩ cubeFace f1I0 f1I1 ∩ binaryPoints (Idx 5 4) = ∅ → False := by
    intro hemp
    have he := fixFace_empty_iff.mpr hemp
    rw [he] at hwF; exact hwF
  have hne : (PartitioningOrbitope 5 4 ∩ cubeFace f1I0 f1I1 ∩ binaryPoints (Idx 5 4)).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    exact hv1 h
  rw [fixFace_eq_cubeFace hne] at hwF
  have hw1 := hwF.2.2 e22 he22_one
  have hw0 : w e22 = 0 := by simp [w, partFaceWitness, he22_not1]
  linarith

private lemma f2_seqFix_ssci_eq :
    SeqFix (fun r => singleConstraintPolytope (ssciConstraint 4 4 r))
      (cubeFace f2I0 f2I1) = cubeFace f2I0 f2I1 := by
  let _ : DecidablePred (fun es : Idx 4 4 × Finset (Idx 4 4) => IsShiftedColumnFor es.1 es.2) :=
    Classical.decPred _
  refine relSeqFix_eq_self_of_all_fixed (isCubeFace_cubeFace f2_disj) fun r => ?_
  apply Set.Subset.antisymm (fixFace_subset _ (isCubeFace_cubeFace f2_disj))
  let P_r := singleConstraintPolytope (ssciConstraint 4 4 r)
  have hex_wit : ∀ (k : Idx 4 4) (b : ℚ), (b = 0 ∨ b = 1) →
      k ∉ f2I0 → k ∉ f2I1 →
      ∃ y ∈ P_r ∩ Set.univ ∩ cubeFace f2I0 f2I1 ∩ binaryPoints (Idx 4 4), y k = b := by
    intro k b hb hk0 hk1
    rcases r with e | i | i | ⟨⟨eBar, T⟩, hsci⟩
    · refine ⟨partFaceWitness f2I1 k b, ⟨⟨⟨⟨binaryPoints_subset_Cube _
          (partFaceWitness_binary f2I1 k hb), ?_⟩, trivial⟩,
          partFaceWitness_mem f2_disj k hk0 hk1
            (by rcases hb with rfl | rfl <;> norm_num)
            (by rcases hb with rfl | rfl <;> norm_num)⟩,
          partFaceWitness_binary f2I1 k hb⟩, ?_⟩
      · change dotQ (ssciConstraint 4 4 (Sum.inl e)).coeff (partFaceWitness f2I1 k b) ≤ 0
        unfold ssciConstraint dotQ
        have hsum : ∑ u : Idx 4 4, (if u = e then (-1 : ℚ) else 0) * partFaceWitness f2I1 k b u =
            -partFaceWitness f2I1 k b e := by
          rw [Finset.sum_eq_single e]
          · simp
          · intro u _ hne; simp [hne]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        have hnn : 0 ≤ partFaceWitness f2I1 k b e :=
          (binaryPoints_subset_Cube _ (partFaceWitness_binary f2I1 k hb) e).1
        linarith
      · rcases hb with rfl | rfl <;> simp [partFaceWitness, hk1]
    · refine ⟨partFaceWitness f2I1 k b, ⟨⟨⟨⟨binaryPoints_subset_Cube _
          (partFaceWitness_binary f2I1 k hb), ?_⟩, trivial⟩,
          partFaceWitness_mem f2_disj k hk0 hk1
            (by rcases hb with rfl | rfl <;> norm_num)
            (by rcases hb with rfl | rfl <;> norm_num)⟩,
          partFaceWitness_binary f2I1 k hb⟩, ?_⟩
      · change dotQ (ssciConstraint 4 4 (Sum.inr (Sum.inl i))).coeff (partFaceWitness f2I1 k b) ≤ 1
        unfold ssciConstraint; rw [dotQ_ite_one]
        let y := partFaceWitness f2I1 k b
        have hrow_r := i.isLt
        by_cases hr1 : i.val + 1 = 1
        · have hsub : rowSet 4 4 (i.val + 1) = f2I1 := by
            ext u; rw [mem_rowSet]; constructor
            · intro hu; have hc := u.col_le_row; have hcp := u.col_pos
              have hur1 : u.row = 1 := hu.trans hr1
              have huc1 : u.col = 1 := by omega
              have heq : u = ⟨1, 1, by omega, by omega, by omega, by omega, by omega⟩ :=
                Idx.ext hur1 huc1
              simp [f2I1, heq]
            · intro hu; have heq : u = ⟨1, 1, by omega, by omega, by omega, by omega, by omega⟩ := by
                simpa [f2I1] using hu
              subst heq; simp [hr1]
          rw [hsub]
          have hf2 : f2I1 = {⟨1, 1, by decide, by decide, by decide, by decide, by decide⟩} := rfl
          rw [hf2, Finset.sum_singleton]
          simp [partFaceWitness]
        · have h11_not : ⟨1, 1, by omega, by omega, by omega, by omega, by omega⟩ ∉
              rowSet 4 4 (i.val + 1) := by
            rw [mem_rowSet]; simp; omega
          have hzero : ∀ u ∈ (rowSet 4 4 (i.val + 1)).erase k, y u = 0 := by
            intro u hu
            rw [Finset.mem_erase] at hu
            have hu1 : u ∉ f2I1 := fun hm => by
              have heq : u = ⟨1, 1, by omega, by omega, by omega, by omega, by omega⟩ := by
                simpa [f2I1] using hm
              rw [heq] at hu; exact h11_not hu.2
            simp [y, partFaceWitness, hu.1, hu1]
          by_cases hk : k ∈ rowSet 4 4 (i.val + 1)
          · rw [← Finset.add_sum_erase _ _ hk, Finset.sum_eq_zero hzero, add_zero]
            exact (binaryPoints_subset_Cube _ (partFaceWitness_binary f2I1 k hb) k).2
          · rw [Finset.sum_eq_zero fun u hu => hzero u (Finset.mem_erase.mpr ⟨fun h => hk (h ▸ hu), hu⟩)]
            norm_num
      · rcases hb with rfl | rfl <;> simp [partFaceWitness, hk1]
    · by_cases hr1 : i.val + 1 = 1
      · refine ⟨partFaceWitness f2I1 k b, ⟨⟨⟨⟨binaryPoints_subset_Cube _
            (partFaceWitness_binary f2I1 k hb), ?_⟩, trivial⟩,
            partFaceWitness_mem f2_disj k hk0 hk1
              (by rcases hb with rfl | rfl <;> norm_num)
              (by rcases hb with rfl | rfl <;> norm_num)⟩,
            partFaceWitness_binary f2I1 k hb⟩, ?_⟩
        · change dotQ (ssciConstraint 4 4 (Sum.inr (Sum.inr (Sum.inl i)))).coeff
            (partFaceWitness f2I1 k b) ≤ -1
          unfold ssciConstraint dotQ
          have hsub : rowSet 4 4 (i.val + 1) = f2I1 := by
            ext u; rw [mem_rowSet]; constructor
            · intro hu; have hc := u.col_le_row; have hcp := u.col_pos
              have hur1 : u.row = 1 := hu.trans hr1
              have huc1 : u.col = 1 := by omega
              have heq : u = ⟨1, 1, by omega, by omega, by omega, by omega, by omega⟩ :=
                Idx.ext hur1 huc1
              simp [f2I1, heq]
            · intro hu; have heq : u = ⟨1, 1, by omega, by omega, by omega, by omega, by omega⟩ := by
                simpa [f2I1] using hu
              subst heq; simp [hr1]
          have heq_sum : ∑ u : Idx 4 4, (if u ∈ rowSet 4 4 (i.val + 1) then (-1 : ℚ) else 0) *
              partFaceWitness f2I1 k b u = - ∑ u ∈ rowSet 4 4 (i.val + 1), partFaceWitness f2I1 k b u := by
            calc ∑ u : Idx 4 4, (if u ∈ rowSet 4 4 (i.val + 1) then (-1 : ℚ) else 0) *
                  partFaceWitness f2I1 k b u
                = - ∑ u : Idx 4 4, (if u ∈ rowSet 4 4 (i.val + 1) then (1 : ℚ) else 0) *
                    partFaceWitness f2I1 k b u := by
                  rw [← Finset.sum_neg_distrib]
                  exact Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
              _ = - ∑ u ∈ rowSet 4 4 (i.val + 1), partFaceWitness f2I1 k b u := by
                  congr 1; exact dotQ_ite_one (rowSet 4 4 (i.val + 1)) (partFaceWitness f2I1 k b)
          rw [heq_sum, hsub]
          have hf2 : f2I1 = {⟨1, 1, by decide, by decide, by decide, by decide, by decide⟩} := rfl
          rw [hf2, Finset.sum_singleton]
          simp [partFaceWitness]
        · rcases hb with rfl | rfl <;> simp [partFaceWitness, hk1]
      · have hex_w : ∃ w : Idx 4 4, w.row = i.val + 1 ∧ w ∉ f2I0 ∧ w ∉ f2I1 ∧ w ≠ k := by
          have hr_ge2 : 2 ≤ i.val + 1 := by omega
          have hr_le4 : i.val + 1 ≤ 4 := i.isLt
          interval_cases hr : i.val + 1
          · let w1 : Idx 4 4 := ⟨2, 1, by omega, by omega, by omega, by omega, by omega⟩
            let w2 : Idx 4 4 := ⟨2, 2, by omega, by omega, by omega, by omega, by omega⟩
            have hne12 : w1 ≠ w2 := fun h => by have := congrArg Idx.col h; simp [w1, w2] at this
            by_cases hkw : k = w1
            · exact ⟨w2, rfl, by simp [w2, f2I0], by simp [w2, f2I1], fun h => hne12 (h.trans hkw).symm⟩
            · exact ⟨w1, rfl, by simp [w1, f2I0], by simp [w1, f2I1], Ne.symm hkw⟩
          · let w1 : Idx 4 4 := ⟨3, 1, by omega, by omega, by omega, by omega, by omega⟩
            let w2 : Idx 4 4 := ⟨3, 3, by omega, by omega, by omega, by omega, by omega⟩
            have hne12 : w1 ≠ w2 := fun h => by have := congrArg Idx.col h; simp [w1, w2] at this
            by_cases hkw : k = w1
            · exact ⟨w2, rfl, by simp [w2, f2I0], by simp [w2, f2I1], fun h => hne12 (h.trans hkw).symm⟩
            · exact ⟨w1, rfl, by simp [w1, f2I0], by simp [w1, f2I1], Ne.symm hkw⟩
          · let w1 : Idx 4 4 := ⟨4, 3, by omega, by omega, by omega, by omega, by omega⟩
            let w2 : Idx 4 4 := ⟨4, 4, by omega, by omega, by omega, by omega, by omega⟩
            have hne12 : w1 ≠ w2 := fun h => by have := congrArg Idx.col h; simp [w1, w2] at this
            by_cases hkw : k = w1
            · exact ⟨w2, rfl, by simp [w2, f2I0], by simp [w2, f2I1], fun h => hne12 (h.trans hkw).symm⟩
            · exact ⟨w1, rfl, by simp [w1, f2I0], by simp [w1, f2I1], Ne.symm hkw⟩
        obtain ⟨w, hwr, hw0, hw1, hwk⟩ := hex_w
        let y : Idx 4 4 → ℚ := fun u => if u ∈ f2I1 ∨ (b = 1 ∧ u = k) ∨ u = w then 1 else 0
        have hy_bin : y ∈ binaryPoints (Idx 4 4) := fun u => by dsimp [y]; split_ifs <;> simp
        refine ⟨y, ⟨⟨⟨⟨binaryPoints_subset_Cube _ hy_bin, ?_⟩, trivial⟩, ?_⟩, hy_bin⟩, ?_⟩
        · change dotQ (ssciConstraint 4 4 (Sum.inr (Sum.inr (Sum.inl i)))).coeff y ≤ -1
          unfold ssciConstraint dotQ
          have heq_sum : ∑ u : Idx 4 4, (if u ∈ rowSet 4 4 (i.val + 1) then (-1 : ℚ) else 0) * y u =
              - ∑ u ∈ rowSet 4 4 (i.val + 1), y u := by
            calc ∑ u : Idx 4 4, (if u ∈ rowSet 4 4 (i.val + 1) then (-1 : ℚ) else 0) * y u
                = - ∑ u : Idx 4 4, (if u ∈ rowSet 4 4 (i.val + 1) then (1 : ℚ) else 0) * y u := by
                  rw [← Finset.sum_neg_distrib]
                  exact Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
              _ = - ∑ u ∈ rowSet 4 4 (i.val + 1), y u := by
                  congr 1; exact dotQ_ite_one (rowSet 4 4 (i.val + 1)) y
          rw [heq_sum]
          have hnn : ∀ u : Idx 4 4, 0 ≤ y u := fun u => (binaryPoints_subset_Cube _ hy_bin u).1
          have h1_le : 1 ≤ ∑ u ∈ rowSet 4 4 (i.val + 1), y u := by
            calc (1 : ℚ) = y w := by simp [y]
              _ ≤ _ := Finset.single_le_sum (fun u _ => hnn u) (mem_rowSet.mpr hwr)
          linarith
        · refine ⟨binaryPoints_subset_Cube _ hy_bin, fun u hu => ?_, fun u hu => ?_⟩
          · dsimp [y]; split_ifs with h
            · rcases h with hu1 | ⟨_, rfl⟩ | rfl
              · exact absurd hu (Finset.disjoint_right.mp f2_disj hu1)
              · exact absurd hu hk0
              · exact absurd hu hw0
            · rfl
          · simp [y, hu]
        · rcases hb with rfl | rfl
          · dsimp [y]; split_ifs with h
            · rcases h with h1 | ⟨h01, _⟩ | rfl
              · exact absurd h1 hk1
              · norm_num at h01
              · exact absurd rfl hwk
            · rfl
          · simp [y]
    · obtain ⟨hc2, Γ, hsr_sc, hsc1, hend, hT⟩ := id hsci
      let v0 : Idx 4 4 := ⟨Γ.startRow, Γ.startNode.col,
        le_trans hsc1 (le_trans hsr_sc.symm.le le_rfl),
        le_trans Γ.start_le_end Γ.end_le_p, hsc1,
        Γ.col_le_row Γ.startRow le_rfl Γ.start_le_end,
        Γ.col_le_q Γ.startRow le_rfl Γ.start_le_end⟩
      have hv0_rc : v0.row = v0.col := hsr_sc
      have hv0_T : v0 ∈ T := by
        dsimp at hT
        rw [← hT, GridPath.sIdxSet, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [GridPath.sSet, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, le_rfl, Γ.start_le_end, rfl, Or.inl rfl⟩
      have hv0_not0 : v0 ∉ f2I0 := fun h => by
        have hrc := hv0_rc
        have hu_cases : v0 = ⟨3, 2, by omega, by omega, by omega, by omega, by omega⟩ ∨
            v0 = ⟨4, 1, by omega, by omega, by omega, by omega, by omega⟩ ∨
            v0 = ⟨4, 2, by omega, by omega, by omega, by omega, by omega⟩ := by
          simpa [f2I0] using h
        rcases hu_cases with heq | heq | heq <;> simp [heq] at hrc
      have hv0_lt : v0.row < eBar.row := by
        have h1 : v0.row ≤ Γ.endRow := Γ.start_le_end
        have h2 : Γ.endNode.row = eBar.diagTail.row := congrArg GridNode.row hend
        have he2 : 2 ≤ eBar.row := le_trans hc2 eBar.col_le_row
        change Γ.endRow = eBar.row - 1 at h2
        omega
      by_cases hbk : b = 1 ∧ k ∈ barSet 4 4 eBar.row eBar.col
      · rcases hbk with ⟨rfl, hk_bar⟩
        let y : Idx 4 4 → ℚ := fun u => if u ∈ insert v0 (insert k f2I1) then 1 else 0
        have hy_bin : y ∈ binaryPoints (Idx 4 4) := fun u => by dsimp [y]; split_ifs <;> simp
        refine ⟨y, ⟨⟨⟨⟨binaryPoints_subset_Cube _ hy_bin, ?_⟩, trivial⟩, ?_⟩, hy_bin⟩, by simp [y]⟩
        · change dotQ (ssciConstraint 4 4 (Sum.inr (Sum.inr (Sum.inr ⟨⟨eBar, T⟩, hsci⟩)))).coeff y ≤ 0
          unfold ssciConstraint dotQ
          have heval : ∑ u : Idx 4 4, ((if u ∈ barSet 4 4 eBar.row eBar.col then (1 : ℚ) else 0) -
                (if u ∈ T then 1 else 0)) * y u =
              (∑ u ∈ barSet 4 4 eBar.row eBar.col, y u) - ∑ u ∈ T, y u := by
            have h1 := dotQ_ite_one (barSet 4 4 eBar.row eBar.col) y
            have h2 := dotQ_ite_one T y
            unfold dotQ at h1 h2
            rw [← h1, ← h2, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun u _ => by ring
          rw [heval, sub_nonpos]
          have hbar_sum : ∑ u ∈ barSet 4 4 eBar.row eBar.col, y u = 1 := by
            rw [← Finset.add_sum_erase _ _ hk_bar]
            have hyk : y k = 1 := by simp [y]
            have hrest : ∑ u ∈ (barSet 4 4 eBar.row eBar.col).erase k, y u = 0 := by
              refine Finset.sum_eq_zero fun u hu => ?_
              rw [Finset.mem_erase] at hu
              have hur := (mem_barSet.mp hu.2).1
              have huv0 : u ≠ v0 := fun h => by rw [h] at hur; omega
              have hu1 : u ∉ f2I1 := fun h => by
                have heq : u = ⟨1, 1, by omega, by omega, by omega, by omega, by omega⟩ := by
                  simpa [f2I1] using h
                have he2 : 2 ≤ eBar.row := le_trans hc2 eBar.col_le_row
                rw [heq] at hur; dsimp at hur; omega
              simp [y, huv0, hu.1, hu1]
            linarith
          have hnn : ∀ u, 0 ≤ y u := fun u => (binaryPoints_subset_Cube _ hy_bin u).1
          have hT_ge : 1 ≤ ∑ u ∈ T, y u := by
            calc (1 : ℚ) = y v0 := by simp [y]
              _ ≤ _ := Finset.single_le_sum (fun u _ => hnn u) hv0_T
          linarith
        · refine ⟨binaryPoints_subset_Cube _ hy_bin, fun u hu => ?_, fun u hu => ?_⟩
          · dsimp [y]; split_ifs with h
            · simp only [Finset.mem_insert] at h
              rcases h with rfl | rfl | hu1
              · exact absurd hu hv0_not0
              · exact absurd hu hk0
              · exact absurd hu (Finset.disjoint_right.mp f2_disj hu1)
            · rfl
          · simp [y, hu]
      · refine ⟨partFaceWitness f2I1 k b, ⟨⟨⟨⟨binaryPoints_subset_Cube _
            (partFaceWitness_binary f2I1 k hb), ?_⟩, trivial⟩,
            partFaceWitness_mem f2_disj k hk0 hk1
              (by rcases hb with rfl | rfl <;> norm_num)
              (by rcases hb with rfl | rfl <;> norm_num)⟩,
            partFaceWitness_binary f2I1 k hb⟩, ?_⟩
        · change dotQ (ssciConstraint 4 4 (Sum.inr (Sum.inr (Sum.inr ⟨⟨eBar, T⟩, hsci⟩)))).coeff
            (partFaceWitness f2I1 k b) ≤ 0
          unfold ssciConstraint dotQ
          let y := partFaceWitness f2I1 k b
          have heval : ∑ u : Idx 4 4, ((if u ∈ barSet 4 4 eBar.row eBar.col then (1 : ℚ) else 0) -
                (if u ∈ T then 1 else 0)) * y u =
              (∑ u ∈ barSet 4 4 eBar.row eBar.col, y u) - ∑ u ∈ T, y u := by
            have h1 := dotQ_ite_one (barSet 4 4 eBar.row eBar.col) y
            have h2 := dotQ_ite_one T y
            unfold dotQ at h1 h2
            rw [← h1, ← h2, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun u _ => by ring
          rw [heval, sub_nonpos]
          have hbar0 : ∑ u ∈ barSet 4 4 eBar.row eBar.col, y u = 0 := by
            refine Finset.sum_eq_zero fun u hu => ?_
            have hur := (mem_barSet.mp hu).1
            have he2 : 2 ≤ eBar.row := le_trans hc2 eBar.col_le_row
            have hu1 : u ∉ f2I1 := fun h => by
              have heq : u = ⟨1, 1, by omega, by omega, by omega, by omega, by omega⟩ := by
                simpa [f2I1] using h
              rw [heq] at hur; dsimp at hur; omega
            rcases hb with rfl | rfl
            · dsimp [y, partFaceWitness]; split_ifs with h1 <;> first | exact absurd h1 hu1 | rfl
            · have huk : u ≠ k := fun h => hbk ⟨rfl, h ▸ hu⟩
              simp [y, partFaceWitness, huk, hu1]
          have hT_nn : 0 ≤ ∑ u ∈ T, y u := Finset.sum_nonneg fun u _ =>
            (binaryPoints_subset_Cube _ (partFaceWitness_binary f2I1 k hb) u).1
          linarith
        · rcases hb with rfl | rfl <;> simp [partFaceWitness, hk1]
  have hne : (P_r ∩ Set.univ ∩ cubeFace f2I0 f2I1 ∩ binaryPoints (Idx 4 4)).Nonempty := by
    let e21 : Idx 4 4 := ⟨2, 1, by omega, by omega, by omega, by omega, by omega⟩
    obtain ⟨y, hy, _⟩ := hex_wit e21 0 (Or.inl rfl) (by decide) (by decide)
    exact ⟨y, hy⟩
  rw [fixFace_eq_cubeFace hne, cubeFace_subset_iff f2_disj]
  constructor
  · intro k hk
    by_contra hk0
    by_cases hk1 : k ∈ f2I1
    · rcases hne with ⟨y, hy⟩
      linarith [mem_fixZero.mp hk y hy, hy.1.2.2.2 k hk1]
    · obtain ⟨y, hy, hy1⟩ := hex_wit k 1 (Or.inr rfl) hk0 hk1
      linarith [mem_fixZero.mp hk y hy]
  · intro k hk
    by_contra hk1
    by_cases hk0 : k ∈ f2I0
    · rcases hne with ⟨y, hy⟩
      linarith [mem_fixOne.mp hk y hy, hy.1.2.2.1 k hk0]
    · obtain ⟨y, hy, hy0⟩ := hex_wit k 0 (Or.inl rfl) hk0 hk1
      linarith [mem_fixOne.mp hk y hy]

private lemma f2_relSeqFix_sci_ne :
    RelSeqFix (partAffSubspace 4 4) (fun r => singleConstraintPolytope (sciConstraint 4 4 r))
      (cubeFace f2I0 f2I1) ≠ cubeFace f2I0 f2I1 := by
  let e43 : Idx 4 4 := ⟨4, 3, by omega, by omega, by omega, by omega, by omega⟩
  let e22 : Idx 4 4 := ⟨2, 2, by omega, by omega, by omega, by omega, by omega⟩
  let r43 : SCIIdx 4 4 := Sum.inr (Sum.inr (Sum.inr ⟨e43, by dsimp [e43]; omega⟩))
  have hsub := relSeqFix_subset_step (partAffSubspace 4 4)
    (fun r => singleConstraintPolytope (sciConstraint 4 4 r)) (isCubeFace_cubeFace f2_disj) r43
  have h22_one : e22 ∈ fixOne (singleConstraintPolytope (sciConstraint 4 4 r43) ∩ partAffSubspace 4 4)
      (cubeFace f2I0 f2I1) := by
    rw [mem_fixOne]
    intro z hz
    have hzP := hz.1.1.1.2
    have hzS := hz.1.1.2
    have hzF := hz.1.2
    have hzbin := hz.2
    change dotQ (sciConstraint 4 4 r43).coeff z ≤ 0 at hzP
    have heval : dotQ (sciConstraint 4 4 r43).coeff z =
        (∑ u ∈ barSet 4 4 4 3, z u) - ∑ u ∈ colSet 4 4 3 2, z u := by
      unfold sciConstraint dotQ
      have h1 := dotQ_ite_one (barSet 4 4 4 3) z
      have h2 := dotQ_ite_one (colSet 4 4 3 2) z
      unfold dotQ at h1 h2
      calc ∑ u : Idx 4 4, ((if u ∈ barSet 4 4 4 3 then (1 : ℚ) else 0) -
            (if u ∈ colSet 4 4 3 2 then 1 else 0)) * z u
          = (∑ u : Idx 4 4, (if u ∈ barSet 4 4 4 3 then (1 : ℚ) else 0) * z u) -
            ∑ u : Idx 4 4, (if u ∈ colSet 4 4 3 2 then (1 : ℚ) else 0) * z u := by
              rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun u _ => by ring
        _ = (∑ u ∈ barSet 4 4 4 3, z u) - ∑ u ∈ colSet 4 4 3 2, z u := by rw [h1, h2]
    have hrow4 : ∑ u ∈ rowSet 4 4 4, z u = 1 := hzS 4 (by omega) (by omega)
    have hsub_bar : rowSet 4 4 4 \ barSet 4 4 4 3 ⊆ f2I0 := by
      intro u hu
      rcases Finset.mem_sdiff.mp hu with ⟨hu_r, hu_b⟩
      have hur := mem_rowSet.mp hu_r
      have hnot3 : ¬ (3 ≤ u.col) := fun hc => hu_b (mem_barSet.mpr ⟨hur, hc⟩)
      have hcp := u.col_pos
      rcases eq_or_lt_of_le (by omega : u.col ≤ 2) with h2 | hlt2
      · let e42 : Idx 4 4 := ⟨4, 2, by omega, by omega, by omega, by omega, by omega⟩
        have he42 : e42 ∈ f2I0 := by simp [e42, f2I0]
        have heq : u = e42 := Idx.ext hur h2
        exact heq ▸ he42
      · let e41 : Idx 4 4 := ⟨4, 1, by omega, by omega, by omega, by omega, by omega⟩
        have he41 : e41 ∈ f2I0 := by simp [e41, f2I0]
        have huc1 : u.col = 1 := by omega
        have heq : u = e41 := Idx.ext hur huc1
        exact heq ▸ he41
    rw [← Finset.sum_sdiff (barSet_subset_rowSet 4 4 4 3)] at hrow4
    have hdiff0 : ∑ u ∈ rowSet 4 4 4 \ barSet 4 4 4 3, z u = 0 :=
      Finset.sum_eq_zero fun u hu => hzF.2.1 u (hsub_bar hu)
    have hcol_sub : colSet 4 4 3 2 = {e22, ⟨3, 2, by omega, by omega, by omega, by omega, by omega⟩} := by
      ext u; rw [mem_colSet]; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨huc, hur⟩
        have hcr := u.col_le_row
        rcases eq_or_lt_of_le (by omega : u.row ≤ 3) with h3 | hlt3
        · right; exact Idx.ext h3 huc
        · left; exact Idx.ext (by dsimp [e22]; omega) (by dsimp [e22]; exact huc)
      · rintro (rfl | rfl)
        · simp [e22]
        · constructor <;> rfl
    have hne_col : e22 ≠ ⟨3, 2, by omega, by omega, by omega, by omega, by omega⟩ := by
      dsimp [e22]; decide
    have hz32 : z ⟨3, 2, by omega, by omega, by omega, by omega, by omega⟩ = 0 :=
      hzF.2.1 _ (by decide)
    rw [heval] at hzP
    rw [hcol_sub, Finset.sum_pair hne_col, hz32, add_zero] at hzP
    rcases hzbin e22 with h0 | h1
    · linarith
    · exact h1
  let v : Idx 4 4 → ℚ := mkRowVec (p := 4) (q := 4) (fun i => match i with | 1 => 1 | 2 => 2 | 3 => 1 | _ => 3)
  have hvP : v ∈ PartitioningOrbitope 4 4 := by
    refine mkRowVec_partOrb (by omega) _ (fun i hi1 hip => by interval_cases i <;> simp [qBound])
      fun i hi1 hip hc2 => by
        interval_cases i <;> simp at hc2 ⊢
        · exact ⟨1, by omega, by omega, rfl⟩
        · exact ⟨2, by omega, by omega, rfl⟩
  have hvF : v ∈ cubeFace f2I0 f2I1 := by
    refine ⟨binaryPoints_subset_Cube _ (mkRowVec_bin _), fun u hu => ?_, fun u hu => ?_⟩
    · have hu_cases : u = ⟨3, 2, by omega, by omega, by omega, by omega, by omega⟩ ∨
          u = ⟨4, 1, by omega, by omega, by omega, by omega, by omega⟩ ∨
          u = ⟨4, 2, by omega, by omega, by omega, by omega, by omega⟩ := by
        simpa [f2I0] using hu
      rcases hu_cases with rfl | rfl | rfl <;> simp [v, mkRowVec]
    · have heq : u = ⟨1, 1, by omega, by omega, by omega, by omega, by omega⟩ := by simpa [f2I1] using hu
      subst heq; simp [v, mkRowVec]
  have hvS : v ∈ singleConstraintPolytope (sciConstraint 4 4 r43) ∩ partAffSubspace 4 4 ∩
      cubeFace f2I0 f2I1 ∩ binaryPoints (Idx 4 4) :=
    ⟨⟨⟨partitioningOrbitope_subset_sci (by omega) r43 hvP,
      (partitioningOrbitope_subset_QEq (by omega) hvP).2⟩, hvF⟩, mkRowVec_bin _⟩
  intro heq
  let w := partFaceWitness f2I1 e22 0
  have hwF : w ∈ cubeFace f2I0 f2I1 :=
    partFaceWitness_mem f2_disj e22 (by dsimp [e22]; decide) (by dsimp [e22]; decide) le_rfl (by norm_num)
  rw [← heq] at hwF
  have hw_step : w ∈ relSeqStep (partAffSubspace 4 4)
      (singleConstraintPolytope (sciConstraint 4 4 r43)) (cubeFace f2I0 f2I1) := hsub hwF
  change w ∈ FixFace (singleConstraintPolytope (sciConstraint 4 4 r43) ∩ partAffSubspace 4 4)
    (cubeFace f2I0 f2I1) at hw_step
  rw [fixFace_eq_cubeFace ⟨v, hvS⟩] at hw_step
  have hw1 := hw_step.2.2 e22 h22_one
  have he22_not1 : e22 ∉ f2I1 := by dsimp [e22]; decide
  have hw0 : w e22 = 0 := by simp [w, partFaceWitness, he22_not1]
  linarith

/-- **Theorem 3(1) (Kaibel–Peinhardt–Pfetsch 2011, p. 11):** Explicit separating faces `F¹` on `(5, 4)`
and `F²` on `(4, 4)` witnessing strict inclusions among sequential and simultaneous orbitopal fixing:
1. On `F¹`, `RelSeqFix (partAffSubspace 5 4) S_{CI} F¹ = F¹ ≠ Fix_{F¹}(O^{=}_{5,4})`.
2. On `F²`, `SeqFix S_{SCI} F² = F² ≠ RelSeqFix (partAffSubspace 4 4) S_{CI} F²`.
3. Taking `F³ = F¹`, `RelSeqFix (partAffSubspace 5 4) S_{SCI} F³ = Fix_{F³}(O^{=}_{5,4}) ≠
RelSeqFix (partAffSubspace 5 4) S_{CI} F³`. -/
theorem thm3_part1_separations :
    (RelSeqFix (partAffSubspace 5 4) (fun r => singleConstraintPolytope (sciConstraint 5 4 r))
      (cubeFace f1I0 f1I1) = cubeFace f1I0 f1I1 ∧
     FixFace (PartitioningOrbitope 5 4) (cubeFace f1I0 f1I1) ≠ cubeFace f1I0 f1I1) ∧
    (SeqFix (fun r => singleConstraintPolytope (ssciConstraint 4 4 r))
      (cubeFace f2I0 f2I1) = cubeFace f2I0 f2I1 ∧
     RelSeqFix (partAffSubspace 4 4) (fun r => singleConstraintPolytope (sciConstraint 4 4 r))
      (cubeFace f2I0 f2I1) ≠ cubeFace f2I0 f2I1) ∧
    (RelSeqFix (partAffSubspace 5 4) (fun r => singleConstraintPolytope (ssciConstraint 5 4 r))
      (cubeFace f1I0 f1I1) = FixFace (PartitioningOrbitope 5 4) (cubeFace f1I0 f1I1) ∧
     RelSeqFix (partAffSubspace 5 4) (fun r => singleConstraintPolytope (ssciConstraint 5 4 r))
      (cubeFace f1I0 f1I1) ≠
     RelSeqFix (partAffSubspace 5 4) (fun r => singleConstraintPolytope (sciConstraint 5 4 r))
      (cubeFace f1I0 f1I1)) := by
  refine ⟨⟨f1_relSeqFix_sci_eq, f1_fixFace_ne⟩,
    ⟨f2_seqFix_ssci_eq, f2_relSeqFix_sci_ne⟩, ?_⟩
  have heq := thm3_part2_aff_ssci_eq_sim (p := 5) (q := 4) (by omega) (by omega)
    (isCubeFace_cubeFace f1_disj)
  refine ⟨heq, ?_⟩
  rw [heq, f1_relSeqFix_sci_eq]
  exact f1_fixFace_ne

end Theorem3Part1Separations

end AffineHullAndTheorem3

end PNP.KaibelPP11PartitioningFixingCore
