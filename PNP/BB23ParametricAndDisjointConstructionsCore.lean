/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BB23NonInheritanceConstructionsCore

/-!
# Extended Non-Inheritance, Parametric, and Disjoint Constructions

This module builds the polyhedral constructions of Steffen Borgwardt and Matthias Brugger,
*Circuits in extended formulations*, *Discrete Optimization* **54** (2024), 100825
(`doi:10.1016/j.disopt.2024.100825`, `arXiv:2208.05467v2`), §§3.1–3.3, purely over `ℚ` and `ℕ`:

1. **Hypercube Projection & Low-Dimensional Edge Directions (`Section 1`, Lemmas 4–5):**
   - `piCube n m = piNMLM n m '' hypercube m` (`3 ≤ n`, `n + 1 ≤ m`) with exact H-representation
     `piCubeSys`, non-edge circuit `stdBasis 2 ∉ piNMLM n m '' C(hypercube m)` (Lemma 4), and
     complete vertex/edge characterizations for `piCube n m` and `polyP n` (Lemma 5).
2. **Transportation & Partition Polytopes (`Section 2`, Lemma 9):**
   - `transportPoly n` (`T(n, 2, (1, n - 1))`) and `partitionPoly n` (`P(X, 2, (1, n - 1))`,
     `n ≥ 5`), showing via `lemma2_affIso_circuits` and Lemma 5 that `partitionPoly n` fails
     circuit inheritance from `transportPoly n`.
-/

set_option autoImplicit false

namespace PNP.BB23ParametricAndDisjointConstructionsCore

open scoped Matrix
open PNP.RationalPolyhedronBitSizeCore
open PNP.BB23PolyhedralCircuitsCore
open PNP.BB23HomogenizationAndBalasCore
open PNP.BB23NonInheritanceConstructionsCore

/-! ## Section 1: Hypercube Projection (Lemma 4) and `polyP`/`piCube` Edge Directions -/

section HypercubeAndEdgeDirs

/-- Projected hypercube `π_{n,m}([0, 1]^m) ⊆ ℚ^n` (`3 ≤ n`, `n + 1 ≤ m`). -/
def piCube (n m : ℕ) : Set (Fin n → ℚ) := piNMLM n m '' hypercube m

private theorem fin_ne_mk {n : ℕ} {r : Fin n} {k : ℕ} {hk : k < n} (h : r.val ≠ k) :
    r ≠ ⟨k, hk⟩ :=
  fun he => h (congrArg Fin.val he)

private def piCubeVec {n : ℕ} (hn : 3 ≤ n) (a : Fin 4) : Fin n → ℚ :=
  if a.val = 0 then 0
  else if a.val = 1 then stdBasis ⟨2, by omega⟩
  else if a.val = 2 then stdBasis ⟨0, by omega⟩
  else stdBasis ⟨2, by omega⟩ - stdBasis ⟨1, by omega⟩

private def piCubeLConst (a : Fin 4) : ℚ :=
  if a.val = 0 then 0 else if a.val = 1 then -1 else if a.val = 2 then -2 else 0

private def piCubeUConst (b : Fin 4) : ℚ :=
  if b.val = 0 then 1 else if b.val = 1 then 0 else if b.val = 2 then 0 else 2

private def piCubeLVal {n : ℕ} (hn : 3 ≤ n) (a : Fin 4) (x : Fin n → ℚ) : ℚ :=
  piCubeVec hn a ⬝ᵥ x + piCubeLConst a

private def piCubeUVal {n : ℕ} (hn : 3 ≤ n) (b : Fin 4) (x : Fin n → ℚ) : ℚ :=
  piCubeVec hn b ⬝ᵥ x + piCubeUConst b

private theorem piCubeLVal_0 {n : ℕ} (hn : 3 ≤ n) (x : Fin n → ℚ) :
    piCubeLVal hn ⟨0, by omega⟩ x = 0 := by
  simp [piCubeLVal, piCubeVec, piCubeLConst, zero_dotProduct]

private theorem piCubeLVal_1 {n : ℕ} (hn : 3 ≤ n) (x : Fin n → ℚ) :
    piCubeLVal hn ⟨1, by omega⟩ x = x ⟨2, by omega⟩ - 1 := by
  simp [piCubeLVal, piCubeVec, piCubeLConst, stdBasis_dotProduct]; ring

private theorem piCubeLVal_2 {n : ℕ} (hn : 3 ≤ n) (x : Fin n → ℚ) :
    piCubeLVal hn ⟨2, by omega⟩ x = x ⟨0, by omega⟩ - 2 := by
  simp [piCubeLVal, piCubeVec, piCubeLConst, stdBasis_dotProduct]; ring

private theorem piCubeLVal_3 {n : ℕ} (hn : 3 ≤ n) (x : Fin n → ℚ) :
    piCubeLVal hn ⟨3, by omega⟩ x = x ⟨2, by omega⟩ - x ⟨1, by omega⟩ := by
  simp [piCubeLVal, piCubeVec, piCubeLConst, sub_dotProduct, stdBasis_dotProduct]

private theorem piCubeUVal_0 {n : ℕ} (hn : 3 ≤ n) (x : Fin n → ℚ) :
    piCubeUVal hn ⟨0, by omega⟩ x = 1 := by
  simp [piCubeUVal, piCubeVec, piCubeUConst, zero_dotProduct]

private theorem piCubeUVal_1 {n : ℕ} (hn : 3 ≤ n) (x : Fin n → ℚ) :
    piCubeUVal hn ⟨1, by omega⟩ x = x ⟨2, by omega⟩ := by
  simp [piCubeUVal, piCubeVec, piCubeUConst, stdBasis_dotProduct]

private theorem piCubeUVal_2 {n : ℕ} (hn : 3 ≤ n) (x : Fin n → ℚ) :
    piCubeUVal hn ⟨2, by omega⟩ x = x ⟨0, by omega⟩ := by
  simp [piCubeUVal, piCubeVec, piCubeUConst, stdBasis_dotProduct]

private theorem piCubeUVal_3 {n : ℕ} (hn : 3 ≤ n) (x : Fin n → ℚ) :
    piCubeUVal hn ⟨3, by omega⟩ x = x ⟨2, by omega⟩ - x ⟨1, by omega⟩ + 2 := by
  simp [piCubeUVal, piCubeVec, piCubeUConst, sub_dotProduct, stdBasis_dotProduct]

private theorem piCubeLVal_eq {n : ℕ} (hn : 3 ≤ n) (a : Fin 4) (x : Fin n → ℚ) :
    piCubeLVal hn a x =
      if a.val = 0 then 0
      else if a.val = 1 then x ⟨2, by omega⟩ - 1
      else if a.val = 2 then x ⟨0, by omega⟩ - 2
      else x ⟨2, by omega⟩ - x ⟨1, by omega⟩ := by
  rcases a with ⟨av, ha⟩
  rcases (by omega : av = 0 ∨ av = 1 ∨ av = 2 ∨ av = 3) with rfl | rfl | rfl | rfl
  · rw [piCubeLVal_0]; dsimp only; rw [ite_eq_left rfl]
  · rw [piCubeLVal_1]; dsimp only; rw [ite_eq_right (by omega), ite_eq_left rfl]
  · rw [piCubeLVal_2]; dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  · rw [piCubeLVal_3]; dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem piCubeUVal_eq {n : ℕ} (hn : 3 ≤ n) (b : Fin 4) (x : Fin n → ℚ) :
    piCubeUVal hn b x =
      if b.val = 0 then 1
      else if b.val = 1 then x ⟨2, by omega⟩
      else if b.val = 2 then x ⟨0, by omega⟩
      else x ⟨2, by omega⟩ - x ⟨1, by omega⟩ + 2 := by
  rcases b with ⟨bv, hb⟩
  rcases (by omega : bv = 0 ∨ bv = 1 ∨ bv = 2 ∨ bv = 3) with rfl | rfl | rfl | rfl
  · rw [piCubeUVal_0]; dsimp only; rw [ite_eq_left rfl]
  · rw [piCubeUVal_1]; dsimp only; rw [ite_eq_right (by omega), ite_eq_left rfl]
  · rw [piCubeUVal_2]; dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  · rw [piCubeUVal_3]; dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

private def piCubeRow {n : ℕ} (hn : 3 ≤ n) (r : Fin (16 + 2 * n)) : Fin n → ℚ :=
  if _ : r.val < 16 then
    piCubeVec hn ⟨r.val / 4, by omega⟩ - piCubeVec hn ⟨r.val % 4, by omega⟩
  else if h3 : 3 ≤ (r.val - 16) / 2 then
    if (r.val - 16) % 2 = 0 then -stdBasis ⟨(r.val - 16) / 2, by omega⟩
    else stdBasis ⟨(r.val - 16) / 2, by omega⟩
  else 0

private def piCubeRhs (n : ℕ) (r : Fin (16 + 2 * n)) : ℚ :=
  if _ : r.val < 16 then
    piCubeUConst ⟨r.val % 4, by omega⟩ - piCubeLConst ⟨r.val / 4, by omega⟩
  else if _ : 3 ≤ (r.val - 16) / 2 then
    if (r.val - 16) % 2 = 0 then 0 else 2
  else 1

/-- H-representation system for `piCube n m` (`3 ≤ n`). -/
def piCubeSys (n : ℕ) (hn : 3 ≤ n) : LinSys 0 (16 + 2 * n) n :=
  ⟨0, 0, Matrix.of (piCubeRow hn), piCubeRhs n⟩

private theorem piCubeSys_row_ab {n : ℕ} (hn : 3 ≤ n) (x : Fin n → ℚ) (a b : Fin 4) :
    ((piCubeSys n hn).B *ᵥ x) ⟨4 * a.val + b.val, by omega⟩ -
        (piCubeSys n hn).d ⟨4 * a.val + b.val, by omega⟩ =
      piCubeLVal hn a x - piCubeUVal hn b x := by
  change piCubeRow hn ⟨4 * a.val + b.val, by omega⟩ ⬝ᵥ x -
    piCubeRhs n ⟨4 * a.val + b.val, by omega⟩ = _
  have hlt : 4 * a.val + b.val < 16 := by omega
  have hdiv : (⟨(4 * a.val + b.val) / 4, by omega⟩ : Fin 4) = a := Fin.ext (by dsimp; omega)
  have hmod : (⟨(4 * a.val + b.val) % 4, by omega⟩ : Fin 4) = b := Fin.ext (by dsimp; omega)
  dsimp only [piCubeRow, piCubeRhs]
  simp only [hlt, ↓reduceDIte, hdiv, hmod, sub_dotProduct, piCubeLVal, piCubeUVal]
  ring

private theorem piCubeSys_row_even {n : ℕ} (hn : 3 ≤ n) (x : Fin n → ℚ) (i : Fin n)
    (hi : 3 ≤ i.val) :
    ((piCubeSys n hn).B *ᵥ x) ⟨16 + 2 * i.val, by omega⟩ = -x i ∧
      (piCubeSys n hn).d ⟨16 + 2 * i.val, by omega⟩ = 0 := by
  have hnlt : ¬ (16 + 2 * i.val < 16) := by omega
  have h3 : 3 ≤ (16 + 2 * i.val - 16) / 2 := by omega
  have hid : (⟨(16 + 2 * i.val - 16) / 2, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
  have hmod : (16 + 2 * i.val - 16) % 2 = 0 := by omega
  constructor
  · change piCubeRow hn ⟨16 + 2 * i.val, by omega⟩ ⬝ᵥ x = -x i
    dsimp only [piCubeRow]
    simp only [hnlt, h3, ↓reduceDIte, hmod, ↓reduceIte, hid, neg_dotProduct, stdBasis_dotProduct]
  · change piCubeRhs n ⟨16 + 2 * i.val, by omega⟩ = 0
    dsimp only [piCubeRhs]
    simp only [hnlt, h3, ↓reduceDIte, hmod, ↓reduceIte]

private theorem piCubeSys_row_odd {n : ℕ} (hn : 3 ≤ n) (x : Fin n → ℚ) (i : Fin n)
    (hi : 3 ≤ i.val) :
    ((piCubeSys n hn).B *ᵥ x) ⟨16 + 2 * i.val + 1, by omega⟩ = x i ∧
      (piCubeSys n hn).d ⟨16 + 2 * i.val + 1, by omega⟩ = 2 := by
  have hnlt : ¬ (16 + 2 * i.val + 1 < 16) := by omega
  have h3 : 3 ≤ (16 + 2 * i.val + 1 - 16) / 2 := by omega
  have hid : (⟨(16 + 2 * i.val + 1 - 16) / 2, by omega⟩ : Fin n) = i :=
    Fin.ext (by dsimp; omega)
  have hmod : (16 + 2 * i.val + 1 - 16) % 2 ≠ 0 := by omega
  constructor
  · change piCubeRow hn ⟨16 + 2 * i.val + 1, by omega⟩ ⬝ᵥ x = x i
    dsimp only [piCubeRow]
    simp only [hnlt, h3, ↓reduceDIte, hmod, ↓reduceIte, hid, stdBasis_dotProduct]
  · change piCubeRhs n ⟨16 + 2 * i.val + 1, by omega⟩ = 2
    dsimp only [piCubeRhs]
    simp only [hnlt, h3, ↓reduceDIte, hmod, ↓reduceIte]

private theorem mem_piCubeSys_iff {n : ℕ} (hn : 3 ≤ n) (x : Fin n → ℚ) :
    x ∈ (piCubeSys n hn).poly ↔
      (∀ a b : Fin 4, piCubeLVal hn a x ≤ piCubeUVal hn b x) ∧
        (∀ i : Fin n, 3 ≤ i.val → 0 ≤ x i ∧ x i ≤ 2) := by
  simp only [LinSys.poly, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, hB⟩
    refine ⟨fun a b => ?_, fun i hi => ?_⟩
    · have hr := hB ⟨4 * a.val + b.val, by omega⟩
      have hsub := piCubeSys_row_ab hn x a b
      linarith
    · obtain ⟨heB, hed⟩ := piCubeSys_row_even hn x i hi
      obtain ⟨hoB, hod⟩ := piCubeSys_row_odd hn x i hi
      have he := hB ⟨16 + 2 * i.val, by omega⟩
      have ho := hB ⟨16 + 2 * i.val + 1, by omega⟩
      rw [heB, hed] at he
      rw [hoB, hod] at ho
      exact ⟨by linarith, by linarith⟩
  · rintro ⟨hLU, htail⟩
    refine ⟨funext fun r => r.elim0, fun r => ?_⟩
    by_cases hr : r.val < 16
    · let a : Fin 4 := ⟨r.val / 4, by omega⟩
      let b : Fin 4 := ⟨r.val % 4, by omega⟩
      have hreq : r = ⟨4 * a.val + b.val, by omega⟩ := Fin.ext (by dsimp [a, b]; omega)
      rw [hreq]
      have hsub := piCubeSys_row_ab hn x a b
      linarith [hLU a b]
    · let i : Fin n := ⟨(r.val - 16) / 2, by omega⟩
      by_cases hi : 3 ≤ (r.val - 16) / 2
      · by_cases hev : (r.val - 16) % 2 = 0
        · have hreq : r = ⟨16 + 2 * i.val, by omega⟩ := Fin.ext (by dsimp [i]; omega)
          obtain ⟨heB, hed⟩ := piCubeSys_row_even hn x i (by dsimp [i]; exact hi)
          rw [hreq, heB, hed]; linarith [(htail i (by dsimp [i]; exact hi)).1]
        · have hreq : r = ⟨16 + 2 * i.val + 1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
          obtain ⟨hoB, hod⟩ := piCubeSys_row_odd hn x i (by dsimp [i]; exact hi)
          rw [hreq, hoB, hod]; exact (htail i (by dsimp [i]; exact hi)).2
      · have hB : ((piCubeSys n hn).B *ᵥ x) r = 0 := by
          change piCubeRow hn r ⬝ᵥ x = 0
          dsimp only [piCubeRow]
          simp only [hr, hi, ↓reduceDIte, zero_dotProduct]
        have hd : (piCubeSys n hn).d r = 1 := by
          change piCubeRhs n r = 1
          dsimp only [piCubeRhs]
          simp only [hr, hi, ↓reduceDIte]
        rw [hB, hd]; exact zero_le_one

private theorem piNM_mulVec_zero {n m : ℕ} (hn : 3 ≤ n) (hm : n + 1 ≤ m) (y : Fin m → ℚ) :
    (piNM n m *ᵥ y) ⟨0, by omega⟩ = 2 * y ⟨0, by omega⟩ + y ⟨1, by omega⟩ := by
  change (piNM n m ⟨0, by omega⟩) ⬝ᵥ y = _
  simp only [piNM, Matrix.of_apply, dotProduct, ↓reduceIte]
  let f0 : Fin m → ℚ := fun c => if c = ⟨0, by omega⟩ then 2 * y c else 0
  let f1 : Fin m → ℚ := fun c => if c = ⟨1, by omega⟩ then y c else 0
  have hcongr : ∀ c : Fin m, (if c.val = 0 then (2 : ℚ) else if c.val = 1 then 1 else 0) * y c =
      f0 c + f1 c := fun c => by
    dsimp only [f0, f1]
    by_cases h0 : c.val = 0
    · have hc0 : c = ⟨0, by omega⟩ := Fin.ext h0
      have hc01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
      rw [hc0]; dsimp only; simp only [hc01, ↓reduceIte, add_zero]
    · by_cases h1 : c.val = 1
      · have hc1 : c = ⟨1, by omega⟩ := Fin.ext h1
        have h10 : (1 : ℕ) ≠ 0 := by omega
        have hc10 : (⟨1, by omega⟩ : Fin m) ≠ ⟨0, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        rw [hc1]; dsimp only; simp only [h10, hc10, ↓reduceIte, zero_add, one_mul]
      · have hc0 : c ≠ ⟨0, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        have hc1 : c ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        simp only [h0, h1, hc0, hc1, ↓reduceIte, zero_mul, add_zero]
  rw [Finset.sum_congr rfl fun c _ => hcongr c, Finset.sum_add_distrib]
  simp only [f0, f1, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem piNM_mulVec_one {n m : ℕ} (hn : 3 ≤ n) (hm : n + 1 ≤ m) (y : Fin m → ℚ) :
    (piNM n m *ᵥ y) ⟨1, by omega⟩ = 2 * y ⟨2, by omega⟩ + y ⟨3, by omega⟩ := by
  change (piNM n m ⟨1, by omega⟩) ⬝ᵥ y = _
  simp only [piNM, Matrix.of_apply, dotProduct, one_ne_zero, ↓reduceIte]
  let f2 : Fin m → ℚ := fun c => if c = ⟨2, by omega⟩ then 2 * y c else 0
  let f3 : Fin m → ℚ := fun c => if c = ⟨3, by omega⟩ then y c else 0
  have hcongr : ∀ c : Fin m, (if c.val = 2 then (2 : ℚ) else if c.val = 3 then 1 else 0) * y c =
      f2 c + f3 c := fun c => by
    dsimp only [f2, f3]
    by_cases h2 : c.val = 2
    · have hc2 : c = ⟨2, by omega⟩ := Fin.ext h2
      have hc23 : (⟨2, by omega⟩ : Fin m) ≠ ⟨3, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
      rw [hc2]; dsimp only; simp only [hc23, ↓reduceIte, add_zero]
    · by_cases h3 : c.val = 3
      · have hc3 : c = ⟨3, by omega⟩ := Fin.ext h3
        have h32 : (3 : ℕ) ≠ 2 := by omega
        have hc32 : (⟨3, by omega⟩ : Fin m) ≠ ⟨2, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        rw [hc3]; dsimp only; simp only [h32, hc32, ↓reduceIte, zero_add, one_mul]
      · have hc2 : c ≠ ⟨2, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        have hc3 : c ≠ ⟨3, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        simp only [h2, h3, hc2, hc3, ↓reduceIte, zero_mul, add_zero]
  rw [Finset.sum_congr rfl fun c _ => hcongr c, Finset.sum_add_distrib]
  simp only [f2, f3, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem piNM_mulVec_two {n m : ℕ} (hn : 3 ≤ n) (hm : n + 1 ≤ m) (y : Fin m → ℚ) :
    (piNM n m *ᵥ y) ⟨2, by omega⟩ = y ⟨1, by omega⟩ + y ⟨3, by omega⟩ := by
  change (piNM n m ⟨2, by omega⟩) ⬝ᵥ y = _
  simp only [piNM, Matrix.of_apply, dotProduct, show (2 : ℕ) ≠ 0 by omega,
    show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
  let f1 : Fin m → ℚ := fun c => if c = ⟨1, by omega⟩ then y c else 0
  let f3 : Fin m → ℚ := fun c => if c = ⟨3, by omega⟩ then y c else 0
  have hcongr : ∀ c : Fin m, (if c.val = 1 then (1 : ℚ) else if c.val = 3 then 1 else 0) * y c =
      f1 c + f3 c := fun c => by
    dsimp only [f1, f3]
    by_cases h1 : c.val = 1
    · have hc1 : c = ⟨1, by omega⟩ := Fin.ext h1
      have hc13 : (⟨1, by omega⟩ : Fin m) ≠ ⟨3, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
      rw [hc1]; dsimp only; simp only [hc13, ↓reduceIte, one_mul, add_zero]
    · by_cases h3 : c.val = 3
      · have hc3 : c = ⟨3, by omega⟩ := Fin.ext h3
        have h31 : (3 : ℕ) ≠ 1 := by omega
        have hc31 : (⟨3, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        rw [hc3]; dsimp only; simp only [h31, hc31, ↓reduceIte, zero_add, one_mul]
      · have hc1 : c ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        have hc3 : c ≠ ⟨3, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        simp only [h1, h3, hc1, hc3, ↓reduceIte, zero_mul, add_zero]
  rw [Finset.sum_congr rfl fun c _ => hcongr c, Finset.sum_add_distrib]
  simp only [f1, f3, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem piNM_mulVec_ge_three {n m : ℕ} (hm : n + 1 ≤ m) (y : Fin m → ℚ)
    (i : Fin n) (hi : 3 ≤ i.val) :
    (piNM n m *ᵥ y) i = 2 * y ⟨i.val + 1, by omega⟩ := by
  change (piNM n m i) ⬝ᵥ y = _
  simp only [piNM, Matrix.of_apply, dotProduct, show i.val ≠ 0 by omega,
    show i.val ≠ 1 by omega, show i.val ≠ 2 by omega, ↓reduceIte]
  rw [Finset.sum_eq_single ⟨i.val + 1, by omega⟩]
  · simp
  · intro c _ hne
    have hcne : c.val ≠ i.val + 1 := fun h => hne (Fin.ext h)
    simp [hcne]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- `(piCubeSys n hn).poly = piCube n m` (`3 ≤ n`, `n + 1 ≤ m`). -/
theorem piCubeSys_poly {n m : ℕ} (hn : 3 ≤ n) (hm : n + 1 ≤ m) :
    (piCubeSys n hn).poly = piCube n m := by
  ext x
  rw [mem_piCubeSys_iff hn]
  constructor
  · rintro ⟨hLU, htail⟩
    let L0 : ℚ := piCubeLVal hn ⟨0, by omega⟩ x
    let L1 : ℚ := piCubeLVal hn ⟨1, by omega⟩ x
    let L2 : ℚ := piCubeLVal hn ⟨2, by omega⟩ x
    let L3 : ℚ := piCubeLVal hn ⟨3, by omega⟩ x
    let y1 : ℚ := max (max L0 L1) (max L2 L3)
    have hL0 : L0 ≤ y1 := le_trans (le_max_left L0 L1) (le_max_left _ _)
    have hL1 : L1 ≤ y1 := le_trans (le_max_right L0 L1) (le_max_left _ _)
    have hL2 : L2 ≤ y1 := le_trans (le_max_left L2 L3) (le_max_right _ _)
    have hL3 : L3 ≤ y1 := le_trans (le_max_right L2 L3) (le_max_right _ _)
    have hy1_U : ∀ b : Fin 4, y1 ≤ piCubeUVal hn b x := fun b =>
      max_le (max_le (hLU _ b) (hLU _ b)) (max_le (hLU _ b) (hLU _ b))
    have hU0 := hy1_U ⟨0, by omega⟩; rw [piCubeUVal_0] at hU0
    have hU1 := hy1_U ⟨1, by omega⟩; rw [piCubeUVal_1] at hU1
    have hU2 := hy1_U ⟨2, by omega⟩; rw [piCubeUVal_2] at hU2
    have hU3 := hy1_U ⟨3, by omega⟩; rw [piCubeUVal_3] at hU3
    dsimp only [L0, L1, L2, L3] at hL0 hL1 hL2 hL3
    rw [piCubeLVal_0] at hL0
    rw [piCubeLVal_1] at hL1
    rw [piCubeLVal_2] at hL2
    rw [piCubeLVal_3] at hL3
    let y : Fin m → ℚ := fun k =>
      if k.val = 0 then (x ⟨0, by omega⟩ - y1) / 2
      else if k.val = 1 then y1
      else if k.val = 2 then (x ⟨1, by omega⟩ - x ⟨2, by omega⟩ + y1) / 2
      else if k.val = 3 then x ⟨2, by omega⟩ - y1
      else if h : k.val ≤ n then x ⟨k.val - 1, by omega⟩ / 2
      else 0
    refine ⟨y, fun k => ?_, ?_⟩
    · dsimp only [y]
      by_cases hk0 : k.val = 0
      · rw [ite_eq_left hk0]; constructor <;> linarith
      · by_cases hk1 : k.val = 1
        · rw [ite_eq_right hk0, ite_eq_left hk1]; exact ⟨by linarith, by linarith⟩
        · by_cases hk2 : k.val = 2
          · rw [ite_eq_right hk0, ite_eq_right hk1, ite_eq_left hk2]
            constructor <;> linarith
          · by_cases hk3 : k.val = 3
            · rw [ite_eq_right hk0, ite_eq_right hk1, ite_eq_right hk2,
                ite_eq_left hk3]
              exact ⟨by linarith, by linarith⟩
            · by_cases hkn : k.val ≤ n
              · rw [ite_eq_right hk0, ite_eq_right hk1, ite_eq_right hk2,
                  ite_eq_right hk3, dite_eq_left hkn]
                have htb := htail ⟨k.val - 1, by omega⟩ (by dsimp; omega)
                constructor <;> linarith
              · rw [ite_eq_right hk0, ite_eq_right hk1, ite_eq_right hk2,
                  ite_eq_right hk3, dite_eq_right hkn]
                exact ⟨le_rfl, zero_le_one⟩
    · ext r
      change (piNM n m *ᵥ y) r = x r
      have hy0 : y ⟨0, by omega⟩ = (x ⟨0, by omega⟩ - y1) / 2 := rfl
      have hy1 : y ⟨1, by omega⟩ = y1 := rfl
      have hy2 : y ⟨2, by omega⟩ = (x ⟨1, by omega⟩ - x ⟨2, by omega⟩ + y1) / 2 := rfl
      have hy3 : y ⟨3, by omega⟩ = x ⟨2, by omega⟩ - y1 := rfl
      rcases Nat.lt_trichotomy r.val 2 with hr2 | hr2 | hr2
      · by_cases hr0 : r.val = 0
        · have hreq : r = ⟨0, by omega⟩ := Fin.ext hr0
          rw [hreq, piNM_mulVec_zero hn hm, hy0, hy1]; ring
        · have hreq : r = ⟨1, by omega⟩ := Fin.ext (by dsimp; have := r.isLt; omega)
          rw [hreq, piNM_mulVec_one hn hm, hy2, hy3]; ring
      · have hreq : r = ⟨2, by omega⟩ := Fin.ext hr2
        rw [hreq, piNM_mulVec_two hn hm, hy1, hy3]; ring
      · rw [piNM_mulVec_ge_three hm y r (by omega)]
        dsimp only [y]
        have h0 : r.val + 1 ≠ 0 := by omega
        have h1 : r.val + 1 ≠ 1 := by omega
        have h2 : r.val + 1 ≠ 2 := by omega
        have h3 : r.val + 1 ≠ 3 := by omega
        have hle : r.val + 1 ≤ n := by omega
        rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
          dite_eq_left hle]
        have hreq : (⟨r.val + 1 - 1, by omega⟩ : Fin n) = r := Fin.ext (by dsimp)
        rw [hreq]; ring
  · rintro ⟨y, hy, rfl⟩
    refine ⟨fun a b => ?_, fun i hi => ?_⟩
    · have hL : piCubeLVal hn a (piNMLM n m y) ≤ y ⟨1, by omega⟩ := by
        rcases a with ⟨av, ha⟩
        rcases (by omega : av = 0 ∨ av = 1 ∨ av = 2 ∨ av = 3) with rfl | rfl | rfl | rfl
        · rw [piCubeLVal_0]; exact (hy ⟨1, by omega⟩).1
        · rw [piCubeLVal_1]; change (piNM n m *ᵥ y) ⟨2, by omega⟩ - 1 ≤ y ⟨1, by omega⟩
          rw [piNM_mulVec_two hn hm]; linarith [(hy ⟨3, by omega⟩).2]
        · rw [piCubeLVal_2]; change (piNM n m *ᵥ y) ⟨0, by omega⟩ - 2 ≤ y ⟨1, by omega⟩
          rw [piNM_mulVec_zero hn hm]; linarith [(hy ⟨0, by omega⟩).2]
        · rw [piCubeLVal_3]
          change (piNM n m *ᵥ y) ⟨2, by omega⟩ - (piNM n m *ᵥ y) ⟨1, by omega⟩ ≤ y ⟨1, by omega⟩
          rw [piNM_mulVec_two hn hm, piNM_mulVec_one hn hm]; linarith [(hy ⟨2, by omega⟩).1]
      have hU : y ⟨1, by omega⟩ ≤ piCubeUVal hn b (piNMLM n m y) := by
        rcases b with ⟨bv, hb⟩
        rcases (by omega : bv = 0 ∨ bv = 1 ∨ bv = 2 ∨ bv = 3) with rfl | rfl | rfl | rfl
        · rw [piCubeUVal_0]; exact (hy ⟨1, by omega⟩).2
        · rw [piCubeUVal_1]; change y ⟨1, by omega⟩ ≤ (piNM n m *ᵥ y) ⟨2, by omega⟩
          rw [piNM_mulVec_two hn hm]; linarith [(hy ⟨3, by omega⟩).1]
        · rw [piCubeUVal_2]; change y ⟨1, by omega⟩ ≤ (piNM n m *ᵥ y) ⟨0, by omega⟩
          rw [piNM_mulVec_zero hn hm]; linarith [(hy ⟨0, by omega⟩).1]
        · rw [piCubeUVal_3]
          change y ⟨1, by omega⟩ ≤ (piNM n m *ᵥ y) ⟨2, by omega⟩ - (piNM n m *ᵥ y) ⟨1, by omega⟩ + 2
          rw [piNM_mulVec_two hn hm, piNM_mulVec_one hn hm]; linarith [(hy ⟨2, by omega⟩).2]
      exact le_trans hL hU
    · change 0 ≤ (piNM n m *ᵥ y) i ∧ (piNM n m *ᵥ y) i ≤ 2
      rw [piNM_mulVec_ge_three hm y i hi]
      exact ⟨by linarith [(hy ⟨i.val + 1, by omega⟩).1],
        by linarith [(hy ⟨i.val + 1, by omega⟩).2]⟩

/-- `piCube n m` is a rational polyhedron (`3 ≤ n`, `n + 1 ≤ m`). -/
theorem piCube_isRationalPolyhedron {n m : ℕ} (hn : 3 ≤ n) (hm : n + 1 ≤ m) :
    IsRationalPolyhedron (piCube n m) :=
  ⟨16 + 2 * n, (piCubeSys n hn).B, (piCubeSys n hn).d, by
    rw [← piCubeSys_poly hn hm]; ext x
    simp only [LinSys.poly, Set.mem_ofPred_eq]
    exact ⟨fun h => h.2, fun h => ⟨funext fun r => r.elim0, h⟩⟩⟩

/-- Coordinatewise bounds `0 ≤ x i ≤ 3` on `piCube n m` (`3 ≤ n`, `n + 1 ≤ m`). -/
theorem piCube_coord_bounds {n m : ℕ} (hn : 3 ≤ n) (hm : n + 1 ≤ m) {x : Fin n → ℚ}
    (hx : x ∈ piCube n m) (i : Fin n) : 0 ≤ x i ∧ x i ≤ 3 := by
  rcases hx with ⟨y, hy, rfl⟩
  change 0 ≤ (piNM n m *ᵥ y) i ∧ (piNM n m *ᵥ y) i ≤ 3
  rcases Nat.lt_trichotomy i.val 2 with hi2 | hi2 | hi2
  · by_cases hi0 : i.val = 0
    · have heq : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [heq, piNM_mulVec_zero hn hm]
      exact ⟨by linarith [(hy ⟨0, by omega⟩).1, (hy ⟨1, by omega⟩).1],
        by linarith [(hy ⟨0, by omega⟩).2, (hy ⟨1, by omega⟩).2]⟩
    · have heq : i = ⟨1, by omega⟩ := Fin.ext (by dsimp; have := i.isLt; omega)
      rw [heq, piNM_mulVec_one hn hm]
      exact ⟨by linarith [(hy ⟨2, by omega⟩).1, (hy ⟨3, by omega⟩).1],
        by linarith [(hy ⟨2, by omega⟩).2, (hy ⟨3, by omega⟩).2]⟩
  · have heq : i = ⟨2, by omega⟩ := Fin.ext hi2
    rw [heq, piNM_mulVec_two hn hm]
    exact ⟨by linarith [(hy ⟨1, by omega⟩).1, (hy ⟨3, by omega⟩).1],
      by linarith [(hy ⟨1, by omega⟩).2, (hy ⟨3, by omega⟩).2]⟩
  · rw [piNM_mulVec_ge_three hm y i hi2]
    exact ⟨by linarith [(hy ⟨i.val + 1, by omega⟩).1],
      by linarith [(hy ⟨i.val + 1, by omega⟩).2]⟩

/-- `piCube n m` is bounded (`|x i| ≤ 3`) and nonempty (`0 ∈ piCube n m`). -/
theorem piCube_bounded_nonempty {n m : ℕ} (hn : 3 ≤ n) (hm : n + 1 ≤ m) :
    IsBounded (piCube n m) ∧ (piCube n m).Nonempty :=
  ⟨⟨3, fun _ hx i =>
      abs_le.mpr ⟨by linarith [(piCube_coord_bounds hn hm hx i).1],
        (piCube_coord_bounds hn hm hx i).2⟩⟩,
    ⟨0, ⟨0, fun _ => ⟨le_rfl, zero_le_one⟩, map_zero _⟩⟩⟩

private theorem piCube_mem_mid {n m : ℕ} (hn : 3 ≤ n) (hm : n + 1 ≤ m) {z : Fin n → ℚ}
    (h0 : 1 ≤ z ⟨0, by omega⟩ ∧ z ⟨0, by omega⟩ ≤ 9 / 8)
    (h1 : 1 ≤ z ⟨1, by omega⟩ ∧ z ⟨1, by omega⟩ ≤ 9 / 8)
    (h2 : 1 / 2 ≤ z ⟨2, by omega⟩ ∧ z ⟨2, by omega⟩ ≤ 5 / 8)
    (ht : ∀ i : Fin n, 3 ≤ i.val → 0 ≤ z i ∧ z i ≤ 2) : z ∈ piCube n m := by
  rw [← piCubeSys_poly hn hm, mem_piCubeSys_iff hn]
  refine ⟨fun a b => ?_, ht⟩
  have hLa : piCubeLVal hn a z ≤ 1 / 8 := by
    rcases a with ⟨av, ha⟩
    rcases (by omega : av = 0 ∨ av = 1 ∨ av = 2 ∨ av = 3) with rfl | rfl | rfl | rfl
    · rw [piCubeLVal_0]; norm_num
    · rw [piCubeLVal_1]; linarith
    · rw [piCubeLVal_2]; linarith
    · rw [piCubeLVal_3]; linarith
  have hUb : 3 / 8 ≤ piCubeUVal hn b z := by
    rcases b with ⟨bv, hb⟩
    rcases (by omega : bv = 0 ∨ bv = 1 ∨ bv = 2 ∨ bv = 3) with rfl | rfl | rfl | rfl
    · rw [piCubeUVal_0]; norm_num
    · rw [piCubeUVal_1]; linarith
    · rw [piCubeUVal_2]; linarith
    · rw [piCubeUVal_3]; linarith
  linarith

private theorem piCube_mem_j0 {n m : ℕ} (hn : 3 ≤ n) (hm : n + 1 ≤ m) {z : Fin n → ℚ}
    (h0 : z ⟨0, by omega⟩ = 0)
    (h1 : 3 / 2 ≤ z ⟨1, by omega⟩ ∧ z ⟨1, by omega⟩ ≤ 13 / 8)
    (h2 : 1 / 2 ≤ z ⟨2, by omega⟩ ∧ z ⟨2, by omega⟩ ≤ 5 / 8)
    (ht : ∀ i : Fin n, 3 ≤ i.val → 0 ≤ z i ∧ z i ≤ 2) : z ∈ piCube n m := by
  rw [← piCubeSys_poly hn hm, mem_piCubeSys_iff hn]
  refine ⟨fun a b => ?_, ht⟩
  have hLa : piCubeLVal hn a z ≤ 0 := by
    rcases a with ⟨av, ha⟩
    rcases (by omega : av = 0 ∨ av = 1 ∨ av = 2 ∨ av = 3) with rfl | rfl | rfl | rfl
    · rw [piCubeLVal_0]
    · rw [piCubeLVal_1]; linarith
    · rw [piCubeLVal_2]; linarith
    · rw [piCubeLVal_3]; linarith
  have hUb : 0 ≤ piCubeUVal hn b z := by
    rcases b with ⟨bv, hb⟩
    rcases (by omega : bv = 0 ∨ bv = 1 ∨ bv = 2 ∨ bv = 3) with rfl | rfl | rfl | rfl
    · rw [piCubeUVal_0]; norm_num
    · rw [piCubeUVal_1]; linarith
    · rw [piCubeUVal_2]; linarith
    · rw [piCubeUVal_3]; linarith
  linarith

private theorem piCube_mem_j1 {n m : ℕ} (hn : 3 ≤ n) (hm : n + 1 ≤ m) {z : Fin n → ℚ}
    (h0 : 3 / 2 ≤ z ⟨0, by omega⟩ ∧ z ⟨0, by omega⟩ ≤ 13 / 8)
    (h1 : z ⟨1, by omega⟩ = 0)
    (h2 : 1 / 2 ≤ z ⟨2, by omega⟩ ∧ z ⟨2, by omega⟩ ≤ 5 / 8)
    (ht : ∀ i : Fin n, 3 ≤ i.val → 0 ≤ z i ∧ z i ≤ 2) : z ∈ piCube n m := by
  rw [← piCubeSys_poly hn hm, mem_piCubeSys_iff hn]
  refine ⟨fun a b => ?_, ht⟩
  rcases a with ⟨av, ha⟩
  rcases b with ⟨bv, hb⟩
  rcases (by omega : av = 0 ∨ av = 1 ∨ av = 2 ∨ av = 3) with rfl | rfl | rfl | rfl <;>
    rcases (by omega : bv = 0 ∨ bv = 1 ∨ bv = 2 ∨ bv = 3) with rfl | rfl | rfl | rfl <;>
    simp only [piCubeLVal_0, piCubeLVal_1, piCubeLVal_2, piCubeLVal_3,
      piCubeUVal_0, piCubeUVal_1, piCubeUVal_2, piCubeUVal_3] <;> linarith

private theorem stdBasis_mem_affDir_of_step {n : ℕ} {F : Set (Fin n → ℚ)} {w d : Fin n → ℚ}
    (hw : w ∈ F) (hw' : w + (1 / 8 : ℚ) • d ∈ F) : d ∈ affDir F := by
  have hs : (1 / 8 : ℚ) • d ∈ affDir F :=
    Submodule.subset_span ⟨w + (1 / 8 : ℚ) • d, hw', w, hw, by ring_nf⟩
  have hsm := Submodule.smul_mem (affDir F) (8 : ℚ) hs
  rwa [smul_smul, show (8 : ℚ) * (1 / 8) = 1 by norm_num, one_smul] at hsm

/-- `stdBasis 2` is a polyhedral circuit of `piCube n m` (`3 ≤ n`, `n + 1 ≤ m`). -/
theorem e2_isCircuit_piCube {n m : ℕ} (hn : 3 ≤ n) (hm : n + 1 ≤ m) :
    IsPolyCircuit (piCube n m) (stdBasis ⟨2, by omega⟩) := by
  obtain ⟨p, q, S, hmin⟩ :=
    exists_minimalDesc (piCube_isRationalPolyhedron hn hm) (piCube_bounded_nonempty hn hm).2
  rw [isPolyCircuit_iff_isCircuit hmin]
  let xstar : Fin n → ℚ := fun i => if i.val = 2 then 1 / 2 else 1
  have hxstar : xstar ∈ piCube n m := piCube_mem_mid hn hm
    ⟨by norm_num [xstar], by norm_num [xstar]⟩ ⟨by norm_num [xstar], by norm_num [xstar]⟩
    ⟨by norm_num [xstar], by norm_num [xstar]⟩
    fun i hi => by simp [xstar, show i.val ≠ 2 by omega]
  have hxstar_step : ∀ k : Fin n, xstar + (1 / 8 : ℚ) • stdBasis k ∈ piCube n m := fun k => by
    have hz : ∀ i : Fin n, (xstar + (1 / 8 : ℚ) • stdBasis k) i =
        xstar i + (if i = k then (1 / 8 : ℚ) else 0) := fun i => by simp [stdBasis_apply]
    refine piCube_mem_mid hn hm ?_ ?_ ?_ (fun i hi => ?_)
    · rw [hz]; dsimp [xstar]; split_ifs <;> norm_num
    · rw [hz]; dsimp [xstar]; split_ifs <;> norm_num
    · rw [hz]; dsimp [xstar]; split_ifs <;> norm_num
    · rw [hz]; dsimp [xstar]; simp only [show i.val ≠ 2 by omega, ↓reduceIte]
      split_ifs <;> norm_num
  have hAe2 : S.A *ᵥ stdBasis ⟨2, by omega⟩ = 0 := by
    have hm2 : stdBasis ⟨2, by omega⟩ ∈ affDir (piCube n m) :=
      stdBasis_mem_affDir_of_step hxstar (hxstar_step ⟨2, by omega⟩)
    rwa [← hmin.ker_eq_affDir] at hm2
  have hFacet_j : ∀ j : Fin n, j ≠ ⟨2, by omega⟩ →
      ∃ (w : Fin n → ℚ) (r : Fin q),
        w ∈ piCube n m ∧ w j = 0 ∧
        (∀ k : Fin n, k ≠ j → (S.B *ᵥ stdBasis k) r = 0) ∧
        (∀ x ∈ piCube n m, x j = 0 ↔ (S.B *ᵥ x) r = S.d r) := by
    intro j hj2
    let Fj : Set (Fin n → ℚ) := {x | x ∈ piCube n m ∧ (-stdBasis j) ⬝ᵥ x = 0}
    let w : Fin n → ℚ := fun i =>
      if j.val = 0 then (if i.val = 0 then 0 else if i.val = 1 then 3 / 2
        else if i.val = 2 then 1 / 2 else 1)
      else if j.val = 1 then (if i.val = 0 then 3 / 2 else if i.val = 1 then 0
        else if i.val = 2 then 1 / 2 else 1)
      else (if i = j then 0 else if i.val = 2 then 1 / 2 else 1)
    have hw_zero : w j = 0 := by
      dsimp only [w]
      by_cases hj0 : j.val = 0
      · rw [ite_eq_left hj0, ite_eq_left hj0]
      · by_cases hj1 : j.val = 1
        · rw [ite_eq_right hj0, ite_eq_left hj1, ite_eq_right hj0, ite_eq_left hj1]
        · rw [ite_eq_right hj0, ite_eq_right hj1, ite_eq_left rfl]
    have hw_step : ∀ k : Fin n, k ≠ j → (w + (1 / 8 : ℚ) • stdBasis k) ∈ piCube n m ∧
        (w + (1 / 8 : ℚ) • stdBasis k) j = 0 := by
      intro k hkj
      have hzj : (w + (1 / 8 : ℚ) • stdBasis k) j = 0 := by
        simp [hw_zero, stdBasis_apply, hkj.symm]
      refine ⟨?_, hzj⟩
      have hz : ∀ i : Fin n, (w + (1 / 8 : ℚ) • stdBasis k) i =
          w i + (if i = k then (1 / 8 : ℚ) else 0) := fun i => by
        simp [stdBasis_apply]
      by_cases hj0 : j.val = 0
      · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj0
        have hw1 : w ⟨1, by omega⟩ = 3 / 2 := by
          dsimp only [w]; rw [ite_eq_left hj0, ite_eq_right (by omega), ite_eq_left rfl]
        have hw2 : w ⟨2, by omega⟩ = 1 / 2 := by
          dsimp only [w]; rw [ite_eq_left hj0, ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_left rfl]
        have hwi : ∀ i : Fin n, 3 ≤ i.val → w i = 1 := fun i hi => by
          dsimp only [w]; rw [ite_eq_left hj0, ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega)]
        refine piCube_mem_j0 hn hm (hjeq ▸ hzj) ?_ ?_ (fun i hi => ?_)
        · rw [hz, hw1]; split_ifs <;> norm_num
        · rw [hz, hw2]; split_ifs <;> norm_num
        · rw [hz, hwi i hi]; split_ifs <;> norm_num
      · by_cases hj1 : j.val = 1
        · have hjeq : j = ⟨1, by omega⟩ := Fin.ext hj1
          have hw0 : w ⟨0, by omega⟩ = 3 / 2 := by
            dsimp only [w]; rw [ite_eq_right hj0, ite_eq_left hj1, ite_eq_left rfl]
          have hw2 : w ⟨2, by omega⟩ = 1 / 2 := by
            dsimp only [w]; rw [ite_eq_right hj0, ite_eq_left hj1,
              ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
          have hwi : ∀ i : Fin n, 3 ≤ i.val → w i = 1 := fun i hi => by
            dsimp only [w]; rw [ite_eq_right hj0, ite_eq_left hj1,
              ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
          refine piCube_mem_j1 hn hm ?_ (hjeq ▸ hzj) ?_ (fun i hi => ?_)
          · rw [hz, hw0]; split_ifs <;> norm_num
          · rw [hz, hw2]; split_ifs <;> norm_num
          · rw [hz, hwi i hi]; split_ifs <;> norm_num
        · have h0j : (⟨0, by omega⟩ : Fin n) ≠ j := (fin_ne_mk hj0).symm
          have h1j : (⟨1, by omega⟩ : Fin n) ≠ j := (fin_ne_mk hj1).symm
          have hw0 : w ⟨0, by omega⟩ = 1 := by
            dsimp only [w]; rw [ite_eq_right hj0, ite_eq_right hj1,
              ite_eq_right h0j, ite_eq_right (by simp)]
          have hw1 : w ⟨1, by omega⟩ = 1 := by
            dsimp only [w]; rw [ite_eq_right hj0, ite_eq_right hj1,
              ite_eq_right h1j, ite_eq_right (by simp)]
          have hw2 : w ⟨2, by omega⟩ = 1 / 2 := by
            dsimp only [w]; rw [ite_eq_right hj0, ite_eq_right hj1,
              ite_eq_right hj2.symm, ite_eq_left rfl]
          refine piCube_mem_mid hn hm ?_ ?_ ?_ (fun i hi => ?_)
          · rw [hz, hw0]; split_ifs <;> norm_num
          · rw [hz, hw1]; split_ifs <;> norm_num
          · rw [hz, hw2]; split_ifs <;> norm_num
          · rw [hz]
            by_cases hij : i = j
            · rw [hij, hw_zero, ite_eq_right hkj.symm]; norm_num
            · have hwi : w i = 1 := by
                dsimp only [w]; rw [ite_eq_right hj0, ite_eq_right hj1,
                  ite_eq_right hij, ite_eq_right (by omega)]
              rw [hwi]; split_ifs <;> norm_num
    have hw_mem : w ∈ piCube n m := by
      by_cases hj0 : j.val = 0
      · have hw0 : w ⟨0, by omega⟩ = 0 := by
          dsimp only [w]; rw [ite_eq_left hj0, ite_eq_left rfl]
        have hw1 : w ⟨1, by omega⟩ = 3 / 2 := by
          dsimp only [w]; rw [ite_eq_left hj0, ite_eq_right (by omega), ite_eq_left rfl]
        have hw2 : w ⟨2, by omega⟩ = 1 / 2 := by
          dsimp only [w]; rw [ite_eq_left hj0, ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_left rfl]
        refine piCube_mem_j0 hn hm hw0 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          (fun i hi => by
            have hwi : w i = 1 := by
              dsimp only [w]; rw [ite_eq_left hj0, ite_eq_right (by omega),
                ite_eq_right (by omega), ite_eq_right (by omega)]
            rw [hwi]; norm_num)
      · by_cases hj1 : j.val = 1
        · have hw0 : w ⟨0, by omega⟩ = 3 / 2 := by
            dsimp only [w]; rw [ite_eq_right hj0, ite_eq_left hj1, ite_eq_left rfl]
          have hw1 : w ⟨1, by omega⟩ = 0 := by
            dsimp only [w]; rw [ite_eq_right hj0, ite_eq_left hj1,
              ite_eq_right (by omega), ite_eq_left rfl]
          have hw2 : w ⟨2, by omega⟩ = 1 / 2 := by
            dsimp only [w]; rw [ite_eq_right hj0, ite_eq_left hj1,
              ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
          refine piCube_mem_j1 hn hm ⟨by linarith, by linarith⟩ hw1 ⟨by linarith, by linarith⟩
            (fun i hi => by
              have hwi : w i = 1 := by
                dsimp only [w]; rw [ite_eq_right hj0, ite_eq_left hj1,
                  ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
              rw [hwi]; norm_num)
        · have h0j : (⟨0, by omega⟩ : Fin n) ≠ j := (fin_ne_mk hj0).symm
          have h1j : (⟨1, by omega⟩ : Fin n) ≠ j := (fin_ne_mk hj1).symm
          have hw0 : w ⟨0, by omega⟩ = 1 := by
            dsimp only [w]; rw [ite_eq_right hj0, ite_eq_right hj1,
              ite_eq_right h0j, ite_eq_right (by simp)]
          have hw1 : w ⟨1, by omega⟩ = 1 := by
            dsimp only [w]; rw [ite_eq_right hj0, ite_eq_right hj1,
              ite_eq_right h1j, ite_eq_right (by simp)]
          have hw2 : w ⟨2, by omega⟩ = 1 / 2 := by
            dsimp only [w]; rw [ite_eq_right hj0, ite_eq_right hj1,
              ite_eq_right hj2.symm, ite_eq_left rfl]
          refine piCube_mem_mid hn hm ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
            ⟨by linarith, by linarith⟩ (fun i hi => by
              dsimp only [w]; rw [ite_eq_right hj0, ite_eq_right hj1]
              split_ifs <;> norm_num)
    have hFj_nonempty : Fj.Nonempty :=
      ⟨w, hw_mem, by rw [neg_dotProduct, stdBasis_dotProduct, hw_zero, neg_zero]⟩
    have hFj_sub : Fj ⊂ piCube n m :=
      ⟨fun _ hx => hx.1, fun hsub => by
        have hx := (hsub hxstar).2
        rw [neg_dotProduct, stdBasis_dotProduct] at hx
        dsimp [xstar] at hx
        simp [show j.val ≠ 2 from fun h => hj2 (Fin.ext h)] at hx⟩
    have hFj_face : IsFace (piCube n m) Fj :=
      ⟨fun _ hx => hx.1, Or.inr ⟨-stdBasis j, 0, fun x hx => by
        rw [neg_dotProduct, stdBasis_dotProduct]
        exact neg_nonpos.mpr (piCube_coord_bounds hn hm hx j).1, rfl⟩⟩
    have hFj_dim : affDim Fj + 1 = affDim (piCube n m) := by
      have hlt := affDim_lt_of_proper_face hFj_nonempty hFj_sub hFj_face
      have hle := affDim_le_face_add_one (P := piCube n m) (-stdBasis j) 0 fun v _ hv0 => by
        rw [neg_dotProduct, stdBasis_dotProduct, neg_eq_zero] at hv0
        have hv_eq : v = ∑ k ∈ Finset.univ.erase j, v k • stdBasis k := by
          ext i; rw [Finset.sum_apply]
          by_cases hij : i = j
          · rw [hij, hv0, Finset.sum_eq_zero]
            intro k hk
            have hjk : j ≠ k := (Finset.mem_erase.mp hk).1.symm
            simp [stdBasis_apply, hjk]
          · rw [Finset.sum_eq_single i]
            · simp [stdBasis_apply]
            · intro k _ hki; simp [stdBasis_apply, hki.symm]
            · intro hi; exact absurd (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩) hi
        rw [hv_eq]
        refine Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ ?_
        have hstep := hw_step k (Finset.mem_erase.mp hk).1
        exact stdBasis_mem_affDir_of_step
          ⟨hw_mem, by rw [neg_dotProduct, stdBasis_dotProduct, hw_zero, neg_zero]⟩
          ⟨hstep.1, by rw [neg_dotProduct, stdBasis_dotProduct, hstep.2, neg_zero]⟩
      change affDim (piCube n m) ≤ affDim Fj + 1 at hle
      omega
    obtain ⟨r, hr_eq, -⟩ := every_facet_of_minimalDesc hmin ⟨hFj_nonempty, hFj_sub, hFj_face, hFj_dim⟩
    have hr_vanish : ∀ k : Fin n, k ≠ j → (S.B *ᵥ stdBasis k) r = 0 := fun k hkj => by
      have hw_in : w ∈ Fj :=
        ⟨hw_mem, by rw [neg_dotProduct, stdBasis_dotProduct, hw_zero, neg_zero]⟩
      have hstep := hw_step k hkj
      have hw'_in : w + (1 / 8 : ℚ) • stdBasis k ∈ Fj :=
        ⟨hstep.1, by rw [neg_dotProduct, stdBasis_dotProduct, hstep.2, neg_zero]⟩
      have h1 : (S.B *ᵥ w) r = S.d r := (hr_eq.subset hw_in).2
      have h2 : (S.B *ᵥ (w + (1 / 8 : ℚ) • stdBasis k)) r = S.d r := (hr_eq.subset hw'_in).2
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2
      linarith
    refine ⟨w, r, hw_mem, hw_zero, hr_vanish, fun x hx => ?_⟩
    have hdot : (-stdBasis j) ⬝ᵥ x = 0 ↔ x j = 0 := by
      rw [neg_dotProduct, stdBasis_dotProduct, neg_eq_zero]
    exact ⟨fun hxj => (hr_eq.subset ⟨hx, hdot.mpr hxj⟩).2,
      fun hBx => hdot.mp (hr_eq.symm.subset ⟨hx, hBx⟩).2⟩
  refine ⟨hAe2, stdBasis_ne_zero _, fun y _ hy0 hsub => ?_⟩
  have hy_zero : ∀ j : Fin n, j ≠ ⟨2, by omega⟩ → y j = 0 := fun j hj2 => by
    obtain ⟨w, r, hw_mem, hwj, hr_van, hr_iff⟩ := hFacet_j j hj2
    have he2r : (S.B *ᵥ stdBasis ⟨2, by omega⟩) r = 0 := hr_van ⟨2, by omega⟩ hj2.symm
    have hyr : (S.B *ᵥ y) r = 0 := by
      by_contra hne
      have hm_s := hsub (mem_supp_iff.mpr hne)
      rw [mem_supp_iff] at hm_s
      exact hm_s he2r
    have hBxj : (S.B *ᵥ stdBasis j) r ≠ 0 := by
      intro h0
      have hx_eq : xstar = w + ∑ k : Fin n, (xstar k - w k) • stdBasis k := by
        ext i; simp [Finset.sum_apply, stdBasis_apply]
      have hBx_eq : (S.B *ᵥ xstar) r = (S.B *ᵥ w) r := by
        conv_lhs => rw [hx_eq]
        rw [Matrix.mulVec_add, Pi.add_apply, Matrix.mulVec_sum, Finset.sum_apply]
        have hsum0 : ∑ k : Fin n, (S.B *ᵥ ((xstar k - w k) • stdBasis k)) r = 0 :=
          Finset.sum_eq_zero fun k _ => by
            rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
            by_cases hkj : k = j
            · subst hkj; rw [h0, mul_zero]
            · rw [hr_van k hkj, mul_zero]
        rw [hsum0, add_zero]
      have hxstar_j := (hr_iff xstar hxstar).mpr (hBx_eq.trans ((hr_iff w hw_mem).mp hwj))
      dsimp [xstar] at hxstar_j
      simp [show j.val ≠ 2 from fun h => hj2 (Fin.ext h)] at hxstar_j
    have hy_exp : y = ∑ k : Fin n, y k • stdBasis k := by
      ext i; simp [Finset.sum_apply, stdBasis_apply]
    have hBy_eq : (S.B *ᵥ y) r = y j * (S.B *ᵥ stdBasis j) r := by
      conv_lhs => rw [hy_exp]
      rw [Matrix.mulVec_sum, Finset.sum_apply, Finset.sum_eq_single j]
      · rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      · intro k _ hkj; rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hr_van k hkj, mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hyr] at hBy_eq
    rcases mul_eq_zero.mp hBy_eq.symm with hj0 | h0
    · exact hj0
    · exact absurd h0 hBxj
  have hy2 : y ⟨2, by omega⟩ ≠ 0 := by
    by_contra h2; apply hy0; ext i
    by_cases hi : i = ⟨2, by omega⟩
    · subst hi; exact h2
    · exact hy_zero i hi
  have hy_smul : y = y ⟨2, by omega⟩ • stdBasis ⟨2, by omega⟩ := by
    ext i
    by_cases hi : i = ⟨2, by omega⟩
    · subst hi; simp [stdBasis_apply]
    · simp [hy_zero i hi, stdBasis_apply, hi]
  rw [hy_smul, Matrix.mulVec_smul, supp_smul hy2]

/-- If both `w + d` and `w - d` lie in `P` at a vertex `w`, then `d = 0`. -/
theorem vertex_no_midpoint_step {n : ℕ} {P : Set (Fin n → ℚ)} {w d : Fin n → ℚ}
    (hw : IsVertex P w) (hp : w + d ∈ P) (hm : w - d ∈ P) : d = 0 := by
  rcases hw.2 with ⟨_, hface⟩
  rcases hface with hemp | ⟨c, δ, hc_le, hface_eq⟩
  · exact absurd hemp (Set.singleton_ne_empty w)
  · have hcw : c ⬝ᵥ w = δ := (hface_eq.subset (Set.mem_singleton w)).2
    have hcp := hc_le _ hp
    have hcm := hc_le _ hm
    rw [dotProduct_add, hcw] at hcp
    rw [dotProduct_sub, hcw] at hcm
    have hcd : c ⬝ᵥ d = 0 := by linarith
    have hmem : w + d ∈ {x | x ∈ P ∧ c ⬝ᵥ x = δ} :=
      ⟨hp, by rw [dotProduct_add, hcw, hcd, add_zero]⟩
    rw [← hface_eq] at hmem
    have heq : w + d = w := hmem
    ext i; have hi := congrFun heq i; simp only [Pi.add_apply] at hi; change d i = 0; linarith

/-- Every vertex `π_{n,m}(y)` (`y ∈ [0, 1]^m`) of `piCube n m` has binary `y_0, y_1, y_2, y_3`. -/
theorem piCube_vertex_preimage_binary {n m : ℕ} (hn : 3 ≤ n) (hm : n + 1 ≤ m)
    {w : Fin n → ℚ} (hw : IsVertex (piCube n m) w) {y : Fin m → ℚ}
    (hy : y ∈ hypercube m) (hyw : piNMLM n m y = w) (k : Fin 4) :
    y ⟨k.val, by omega⟩ = 0 ∨ y ⟨k.val, by omega⟩ = 1 := by
  by_contra hno
  push Not at hno
  let km : Fin m := ⟨k.val, by omega⟩
  have hpos1 : 0 < y km := lt_of_le_of_ne (hy km).1 (Ne.symm hno.1)
  have hpos2 : 0 < 1 - y km := sub_pos.mpr (lt_of_le_of_ne (hy km).2 hno.2)
  let eps : ℚ := min (y km) (1 - y km)
  have heps : 0 < eps := lt_min hpos1 hpos2
  have hyp : y + eps • stdBasis km ∈ hypercube m := fun i => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdBasis_apply]
    split_ifs with hik
    · subst hik; have := min_le_left (y km) (1 - y km); have := min_le_right (y km) (1 - y km)
      exact ⟨by linarith [(hy km).1], by linarith⟩
    · rw [mul_zero, add_zero]; exact hy i
  have hym : y - eps • stdBasis km ∈ hypercube m := fun i => by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, stdBasis_apply]
    split_ifs with hik
    · subst hik; have := min_le_left (y km) (1 - y km); have := min_le_right (y km) (1 - y km)
      exact ⟨by linarith, by linarith [(hy km).2]⟩
    · rw [mul_zero, sub_zero]; exact hy i
  let d := eps • piNMLM n m (stdBasis km)
  have hwd_p : w + d ∈ piCube n m :=
    ⟨y + eps • stdBasis km, hyp, by rw [map_add, map_smul, hyw]⟩
  have hwd_m : w - d ∈ piCube n m :=
    ⟨y - eps • stdBasis km, hym, by rw [map_sub, map_smul, hyw]⟩
  have hd0 := vertex_no_midpoint_step hw hwd_p hwd_m
  have hcol0 : piNMLM n m (stdBasis km) = 0 := (smul_eq_zero.mp hd0).resolve_left heps.ne'
  rcases k with ⟨kv, hk⟩
  rcases (by omega : kv = 0 ∨ kv = 1 ∨ kv = 2 ∨ kv = 3) with rfl | rfl | rfl | rfl
  · have h := congrFun hcol0 ⟨0, by omega⟩
    change (piNM n m *ᵥ stdBasis km) ⟨0, by omega⟩ = 0 at h
    rw [piNM_mulVec_zero hn hm] at h; simp [km, stdBasis_apply] at h
  · have h := congrFun hcol0 ⟨0, by omega⟩
    change (piNM n m *ᵥ stdBasis km) ⟨0, by omega⟩ = 0 at h
    rw [piNM_mulVec_zero hn hm] at h
    have h0 : (⟨0, by omega⟩ : Fin m) ≠ km := Fin.ne_of_val_ne (by dsimp [km]; omega)
    simp [km, h0, stdBasis_apply] at h
  · have h := congrFun hcol0 ⟨1, by omega⟩
    change (piNM n m *ᵥ stdBasis km) ⟨1, by omega⟩ = 0 at h
    rw [piNM_mulVec_one hn hm] at h; simp [km, stdBasis_apply] at h
  · have h := congrFun hcol0 ⟨1, by omega⟩
    change (piNM n m *ᵥ stdBasis km) ⟨1, by omega⟩ = 0 at h
    rw [piNM_mulVec_one hn hm] at h
    have h2 : (⟨2, by omega⟩ : Fin m) ≠ km := Fin.ne_of_val_ne (by dsimp [km]; omega)
    simp [km, h2, stdBasis_apply] at h

private theorem parity_binary_eq {a b c d : ℚ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (hc : c = 0 ∨ c = 1) (hd : d = 0 ∨ d = 1) (heq : 2 * a + b = 2 * c + d) : b = d := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> first | rfl | norm_num at heq

/-- `stdBasis 2` is not an edge direction of `piCube n m` (`3 ≤ n`, `n + 1 ≤ m`). -/
theorem e2_not_isEdgeDir_piCube {n m : ℕ} (hn : 3 ≤ n) (hm : n + 1 ≤ m) :
    ¬ IsEdgeDir (piCube n m) (stdBasis ⟨2, by omega⟩) := by
  rintro ⟨_, hray | ⟨u, v, hadj, c, hc, hEq⟩⟩
  · rcases hray with ⟨r, ⟨hr0, hr_rec, _⟩, _⟩
    have hrec_eq : recSet (piCube n m) = (piCubeSys n hn).recCone := by
      rw [← piCubeSys_poly hn hm]
      exact (piCubeSys n hn).recSet_eq_recCone (by
        rw [piCubeSys_poly hn hm]; exact (piCube_bounded_nonempty hn hm).2)
    have hcone_zero : (piCubeSys n hn).recCone = {0} :=
      ((piCubeSys n hn).isBounded_iff_recCone_eq_zero (by
        rw [piCubeSys_poly hn hm]; exact (piCube_bounded_nonempty hn hm).2)).mp (by
        rw [piCubeSys_poly hn hm]; exact (piCube_bounded_nonempty hn hm).1)
    rw [hrec_eq, hcone_zero, Set.mem_singleton_iff] at hr_rec
    exact hr0 hr_rec
  · have hu_coord : ∀ i : Fin n, i ≠ ⟨2, by omega⟩ → u i = v i := fun i hi2 => by
      have hci := congrFun hEq i
      rw [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, stdBasis_apply] at hci
      simp only [hi2, ↓reduceIte] at hci
      linarith [(mul_eq_zero.mp hci.symm).resolve_left hc]
    have hu2_ne : u ⟨2, by omega⟩ ≠ v ⟨2, by omega⟩ := fun heq => by
      have h2 := congrFun hEq ⟨2, by omega⟩
      rw [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, stdBasis_apply, heq, sub_self, mul_zero] at h2
      simp at h2
    obtain ⟨yu, hyu, rfl⟩ := hadj.2.1.1
    obtain ⟨yv, hyv, rfl⟩ := hadj.2.2.1.1
    have hbu := piCube_vertex_preimage_binary hn hm hadj.2.1 hyu rfl
    have hbv := piCube_vertex_preimage_binary hn hm hadj.2.2.1 hyv rfl
    have hu0 : (piNMLM n m yu) ⟨0, by omega⟩ = (piNMLM n m yv) ⟨0, by omega⟩ :=
      hu_coord ⟨0, by omega⟩ (Fin.ne_of_val_ne (by dsimp; omega))
    have hu1 : (piNMLM n m yu) ⟨1, by omega⟩ = (piNMLM n m yv) ⟨1, by omega⟩ :=
      hu_coord ⟨1, by omega⟩ (Fin.ne_of_val_ne (by dsimp; omega))
    change (piNM n m *ᵥ yu) ⟨0, by omega⟩ = (piNM n m *ᵥ yv) ⟨0, by omega⟩ at hu0
    change (piNM n m *ᵥ yu) ⟨1, by omega⟩ = (piNM n m *ᵥ yv) ⟨1, by omega⟩ at hu1
    rw [piNM_mulVec_zero hn hm, piNM_mulVec_zero hn hm] at hu0
    rw [piNM_mulVec_one hn hm, piNM_mulVec_one hn hm] at hu1
    have hy1_eq := parity_binary_eq (hbu ⟨0, by omega⟩) (hbu ⟨1, by omega⟩)
      (hbv ⟨0, by omega⟩) (hbv ⟨1, by omega⟩) hu0
    have hy3_eq := parity_binary_eq (hbu ⟨2, by omega⟩) (hbu ⟨3, by omega⟩)
      (hbv ⟨2, by omega⟩) (hbv ⟨3, by omega⟩) hu1
    apply hu2_ne
    change (piNM n m *ᵥ yu) ⟨2, by omega⟩ = (piNM n m *ᵥ yv) ⟨2, by omega⟩
    rw [piNM_mulVec_two hn hm, piNM_mulVec_two hn hm]
    dsimp at hy1_eq hy3_eq; linarith

/-- `stdBasis 2` is not in the image of `C(hypercube m)` under `piNMLM n m` (`3 ≤ n`, `n + 1 ≤ m`). -/
theorem e2_not_mem_piNM_hypercube_circuits {n m : ℕ} (hn : 3 ≤ n) (hm : n + 1 ≤ m) :
    ¬ ∃ g : Fin m → ℚ, IsPolyCircuit (hypercube m) g ∧
      piNMLM n m g = stdBasis ⟨2, by omega⟩ := by
  rintro ⟨g, hg, hEq⟩
  rw [hypercube_circuits] at hg
  rcases hg with ⟨i, c, -, rfl⟩
  rw [map_smul] at hEq
  exact (piNM_stdBasis_or_diff_ne_e2 hn hm).1 i c hEq

/-- Borgwardt–Brugger Lemma 4: `piCube n m = piNMLM n m '' hypercube m` (`3 ≤ n`, `n + 1 ≤ m`)
has non-edge circuit `stdBasis 2` which is not the image of any circuit of `hypercube m`. -/
theorem lemma4_piNM_hypercube {n m : ℕ} (hn : 3 ≤ n) (hm : n + 1 ≤ m) :
    IsPolyCircuit (piCube n m) (stdBasis ⟨2, by omega⟩) ∧
      ¬ IsEdgeDir (piCube n m) (stdBasis ⟨2, by omega⟩) ∧
      ¬ ∃ g : Fin m → ℚ, IsPolyCircuit (hypercube m) g ∧
        piNMLM n m g = stdBasis ⟨2, by omega⟩ :=
  ⟨e2_isCircuit_piCube hn hm, e2_not_isEdgeDir_piCube hn hm,
    e2_not_mem_piNM_hypercube_circuits hn hm⟩

/-- `piCube n m` is a subset of `coneR n` (`3 ≤ n`, `n + 1 ≤ m`). -/
theorem piCube_sub_coneR {n m : ℕ} (hn : 3 ≤ n) (hm : n + 1 ≤ m) :
    piCube n m ⊆ coneR n := by
  rw [← piNM_orthant_eq hn hm]
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨y, fun i => (hy i).1, rfl⟩

/-- `polyP n` is a subset of `piCube n m` (`3 ≤ n`, `n + 1 ≤ m`). -/
theorem polyP_sub_piCube {n m : ℕ} (hn : 3 ≤ n) (hm : n + 1 ≤ m) :
    polyP n ⊆ piCube n m := by
  rw [← piNM_unitSimplex_eq hn hm]
  rintro _ ⟨y, ⟨hy_nn, hy_sum⟩, rfl⟩
  exact ⟨y, fun i => ⟨hy_nn i, le_trans
    (Finset.single_le_sum (fun j _ => hy_nn j) (Finset.mem_univ i)) hy_sum⟩, rfl⟩

/-- `piCube n m` is convex (`3 ≤ n`, `n + 1 ≤ m`). -/
theorem piCube_convex {n m : ℕ} (hn : 3 ≤ n) (hm : n + 1 ≤ m) :
    Convex ℚ (piCube n m) := by
  rw [← piCubeSys_poly hn hm]; exact (piCubeSys n hn).poly_convex

private theorem piCube_sharp_bounds {n m : ℕ} (hn : 3 ≤ n) (hm : n + 1 ≤ m) {x : Fin n → ℚ}
    (hx : x ∈ piCube n m) :
    x ⟨0, by omega⟩ - x ⟨2, by omega⟩ ≤ 2 ∧
      x ⟨1, by omega⟩ - x ⟨2, by omega⟩ ≤ 2 ∧
      x ⟨2, by omega⟩ - x ⟨1, by omega⟩ ≤ 1 ∧
      x ⟨2, by omega⟩ - x ⟨0, by omega⟩ ≤ 1 ∧
      (∀ i : Fin n, 3 ≤ i.val → x i ≤ 2) := by
  rcases hx with ⟨y, hy, rfl⟩
  change (piNM n m *ᵥ y) ⟨0, by omega⟩ - (piNM n m *ᵥ y) ⟨2, by omega⟩ ≤ 2 ∧
    (piNM n m *ᵥ y) ⟨1, by omega⟩ - (piNM n m *ᵥ y) ⟨2, by omega⟩ ≤ 2 ∧
    (piNM n m *ᵥ y) ⟨2, by omega⟩ - (piNM n m *ᵥ y) ⟨1, by omega⟩ ≤ 1 ∧
    (piNM n m *ᵥ y) ⟨2, by omega⟩ - (piNM n m *ᵥ y) ⟨0, by omega⟩ ≤ 1 ∧
    ∀ i : Fin n, 3 ≤ i.val → (piNM n m *ᵥ y) i ≤ 2
  rw [piNM_mulVec_zero hn hm, piNM_mulVec_one hn hm, piNM_mulVec_two hn hm]
  refine ⟨by linarith [(hy ⟨0, by omega⟩).2, (hy ⟨3, by omega⟩).1],
    by linarith [(hy ⟨2, by omega⟩).2, (hy ⟨1, by omega⟩).1],
    by linarith [(hy ⟨1, by omega⟩).2, (hy ⟨2, by omega⟩).1],
    by linarith [(hy ⟨3, by omega⟩).2, (hy ⟨0, by omega⟩).1],
    fun i hi => by
      rw [piNM_mulVec_ge_three hm y i hi]; linarith [(hy ⟨i.val + 1, by omega⟩).2]⟩

private theorem piNM_col_ne_zero {n m : ℕ} (hn : 3 ≤ n) (hm : n + 1 ≤ m) {j : Fin m}
    (hj : j.val ≤ n) : piNMLM n m (stdBasis j) ≠ 0 := by
  intro h0eq
  change (piNM n m *ᵥ stdBasis j) = 0 at h0eq
  by_cases hj0 : j.val = 0
  · have h := congrFun h0eq ⟨0, by omega⟩; rw [piNM_mulVec_zero hn hm, stdBasis_apply] at h
    have h1n : (⟨1, by omega⟩ : Fin m) ≠ j := Fin.ne_of_val_ne (by dsimp; omega)
    simp [stdBasis_apply, h1n, show (⟨0, by omega⟩ : Fin m) = j from Fin.ext hj0.symm] at h
  · by_cases hj1 : j.val = 1
    · have h := congrFun h0eq ⟨0, by omega⟩; rw [piNM_mulVec_zero hn hm] at h
      have h0n : (⟨0, by omega⟩ : Fin m) ≠ j := Fin.ne_of_val_ne (by dsimp; omega)
      simp [stdBasis_apply, h0n, show (⟨1, by omega⟩ : Fin m) = j from Fin.ext hj1.symm] at h
    · by_cases hj2 : j.val = 2
      · have h := congrFun h0eq ⟨1, by omega⟩; rw [piNM_mulVec_one hn hm, stdBasis_apply] at h
        have h3n : (⟨3, by omega⟩ : Fin m) ≠ j := Fin.ne_of_val_ne (by dsimp; omega)
        simp [stdBasis_apply, h3n, show (⟨2, by omega⟩ : Fin m) = j from Fin.ext hj2.symm] at h
      · by_cases hj3 : j.val = 3
        · have h := congrFun h0eq ⟨1, by omega⟩; rw [piNM_mulVec_one hn hm] at h
          have h2n : (⟨2, by omega⟩ : Fin m) ≠ j := Fin.ne_of_val_ne (by dsimp; omega)
          simp [stdBasis_apply, h2n, show (⟨3, by omega⟩ : Fin m) = j from Fin.ext hj3.symm] at h
        · have hj4 : 3 ≤ j.val - 1 := by omega
          have h := congrFun h0eq ⟨j.val - 1, by omega⟩
          rw [piNM_mulVec_ge_three hm (stdBasis j) ⟨j.val - 1, by omega⟩ hj4, stdBasis_apply] at h
          simp [show (⟨j.val - 1 + 1, by omega⟩ : Fin m) = j from
            Fin.ext (by dsimp; omega)] at h

private theorem piNM_mulVec_stdBasis_entry {n m : ℕ} (hn : 3 ≤ n) (hm : n + 1 ≤ m) {j : Fin m}
    (_hj : j.val ≤ n) (r : Fin n) :
    (piNMLM n m (stdBasis j)) r =
      if r.val = 0 then (if j.val = 0 then 2 else if j.val = 1 then 1 else 0)
      else if r.val = 1 then (if j.val = 2 then 2 else if j.val = 3 then 1 else 0)
      else if r.val = 2 then (if j.val = 1 ∨ j.val = 3 then 1 else 0)
      else (if j.val = r.val + 1 then 2 else 0) := by
  change (piNM n m *ᵥ stdBasis j) r = _
  rcases Nat.lt_trichotomy r.val 2 with hr2 | hr2 | hr2
  · by_cases hr0 : r.val = 0
    · have hreq : r = ⟨0, by omega⟩ := Fin.ext hr0
      rw [ite_eq_left hr0, hreq, piNM_mulVec_zero hn hm, stdBasis_apply, stdBasis_apply]
      by_cases hj0 : j.val = 0
      · have h0 : (⟨0, by omega⟩ : Fin m) = j := Fin.ext hj0.symm
        have h1 : (⟨1, by omega⟩ : Fin m) ≠ j := (fin_ne_mk (by omega)).symm
        rw [ite_eq_left hj0, ite_eq_left h0, ite_eq_right h1]; ring
      · by_cases hj1 : j.val = 1
        · have h0 : (⟨0, by omega⟩ : Fin m) ≠ j := (fin_ne_mk (by omega)).symm
          have h1 : (⟨1, by omega⟩ : Fin m) = j := Fin.ext hj1.symm
          rw [ite_eq_right hj0, ite_eq_left hj1, ite_eq_right h0, ite_eq_left h1]; ring
        · have h0 : (⟨0, by omega⟩ : Fin m) ≠ j := (fin_ne_mk (by omega)).symm
          have h1 : (⟨1, by omega⟩ : Fin m) ≠ j := (fin_ne_mk (by omega)).symm
          rw [ite_eq_right hj0, ite_eq_right hj1, ite_eq_right h0, ite_eq_right h1]; ring
    · have hr1 : r.val = 1 := by omega
      have hreq : r = ⟨1, by omega⟩ := Fin.ext hr1
      rw [ite_eq_right hr0, ite_eq_left hr1, hreq, piNM_mulVec_one hn hm,
        stdBasis_apply, stdBasis_apply]
      by_cases hj2 : j.val = 2
      · have h2 : (⟨2, by omega⟩ : Fin m) = j := Fin.ext hj2.symm
        have h3 : (⟨3, by omega⟩ : Fin m) ≠ j := (fin_ne_mk (by omega)).symm
        rw [ite_eq_left hj2, ite_eq_left h2, ite_eq_right h3]; ring
      · by_cases hj3 : j.val = 3
        · have h2 : (⟨2, by omega⟩ : Fin m) ≠ j := (fin_ne_mk (by omega)).symm
          have h3 : (⟨3, by omega⟩ : Fin m) = j := Fin.ext hj3.symm
          rw [ite_eq_right hj2, ite_eq_left hj3, ite_eq_right h2, ite_eq_left h3]; ring
        · have h2 : (⟨2, by omega⟩ : Fin m) ≠ j := (fin_ne_mk (by omega)).symm
          have h3 : (⟨3, by omega⟩ : Fin m) ≠ j := (fin_ne_mk (by omega)).symm
          rw [ite_eq_right hj2, ite_eq_right hj3, ite_eq_right h2, ite_eq_right h3]; ring
  · have hreq : r = ⟨2, by omega⟩ := Fin.ext hr2
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hr2,
      hreq, piNM_mulVec_two hn hm, stdBasis_apply, stdBasis_apply]
    by_cases hj1 : j.val = 1
    · have h1 : (⟨1, by omega⟩ : Fin m) = j := Fin.ext hj1.symm
      have h3 : (⟨3, by omega⟩ : Fin m) ≠ j := (fin_ne_mk (by omega)).symm
      rw [ite_eq_left (Or.inl hj1), ite_eq_left h1, ite_eq_right h3]; ring
    · by_cases hj3 : j.val = 3
      · have h1 : (⟨1, by omega⟩ : Fin m) ≠ j := (fin_ne_mk (by omega)).symm
        have h3 : (⟨3, by omega⟩ : Fin m) = j := Fin.ext hj3.symm
        rw [ite_eq_left (Or.inr hj3), ite_eq_right h1, ite_eq_left h3]; ring
      · have h1 : (⟨1, by omega⟩ : Fin m) ≠ j := (fin_ne_mk (by omega)).symm
        have h3 : (⟨3, by omega⟩ : Fin m) ≠ j := (fin_ne_mk (by omega)).symm
        rw [ite_eq_right h1, ite_eq_right h3, ite_eq_right (by omega)]; ring
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      piNM_mulVec_ge_three hm (stdBasis j) r hr2, stdBasis_apply]
    by_cases hjr : j.val = r.val + 1
    · have hreq : (⟨r.val + 1, by omega⟩ : Fin m) = j := Fin.ext hjr.symm
      rw [ite_eq_left hjr, ite_eq_left hreq, mul_one]
    · have hne : (⟨r.val + 1, by omega⟩ : Fin m) ≠ j := Fin.ne_of_val_ne (by dsimp; omega)
      rw [ite_eq_right hjr, ite_eq_right hne, mul_zero]

private theorem piNM_col_eval_cases {n m : ℕ} (hn : 3 ≤ n) (hm : n + 1 ≤ m) {j : Fin m}
    (hj : j.val ≤ n) :
    (j.val = 0 → piNMLM n m (stdBasis j) = (2 : ℚ) • stdBasis ⟨0, by omega⟩) ∧
    (j.val = 1 → piNMLM n m (stdBasis j) = stdBasis ⟨0, by omega⟩ + stdBasis ⟨2, by omega⟩) ∧
    (j.val = 2 → piNMLM n m (stdBasis j) = (2 : ℚ) • stdBasis ⟨1, by omega⟩) ∧
    (j.val = 3 → piNMLM n m (stdBasis j) = stdBasis ⟨1, by omega⟩ + stdBasis ⟨2, by omega⟩) ∧
    (4 ≤ j.val → piNMLM n m (stdBasis j) = (2 : ℚ) • stdBasis ⟨j.val - 1, by omega⟩) := by
  refine ⟨fun hj0 => funext fun r => ?_, fun hj1 => funext fun r => ?_,
    fun hj2 => funext fun r => ?_, fun hj3 => funext fun r => ?_, fun hj4 => funext fun r => ?_⟩ <;>
    rw [piNM_mulVec_stdBasis_entry hn hm hj r]
  · simp only [Pi.smul_apply, smul_eq_mul, stdBasis_apply]
    rcases (by omega : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ 3 ≤ r.val) with hr | hr | hr | hr
    · rw [ite_eq_left hr, ite_eq_left hj0, ite_eq_left (Fin.ext hr : r = ⟨0, by omega⟩), mul_one]
    · rw [ite_eq_right (by omega), ite_eq_left hr, ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (fin_ne_mk (by omega)), mul_zero]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hr, ite_eq_right (by omega),
        ite_eq_right (fin_ne_mk (by omega)), mul_zero]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (fin_ne_mk (by omega)), mul_zero]
  · simp only [Pi.add_apply, stdBasis_apply]
    rcases (by omega : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ 3 ≤ r.val) with hr | hr | hr | hr
    · rw [ite_eq_left hr, ite_eq_right (by omega), ite_eq_left hj1,
        ite_eq_left (Fin.ext hr : r = ⟨0, by omega⟩),
        ite_eq_right (fin_ne_mk (by omega)), add_zero]
    · rw [ite_eq_right (by omega), ite_eq_left hr, ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (fin_ne_mk (by omega)),
        ite_eq_right (fin_ne_mk (by omega)), add_zero]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hr,
        ite_eq_left (Or.inl hj1), ite_eq_right (fin_ne_mk (by omega)),
        ite_eq_left (Fin.ext hr : r = ⟨2, by omega⟩), zero_add]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (fin_ne_mk (by omega)),
        ite_eq_right (fin_ne_mk (by omega)), add_zero]
  · simp only [Pi.smul_apply, smul_eq_mul, stdBasis_apply]
    rcases (by omega : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ 3 ≤ r.val) with hr | hr | hr | hr
    · rw [ite_eq_left hr, ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (fin_ne_mk (by omega)), mul_zero]
    · rw [ite_eq_right (by omega), ite_eq_left hr, ite_eq_left hj2,
        ite_eq_left (Fin.ext hr : r = ⟨1, by omega⟩), mul_one]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hr, ite_eq_right (by omega),
        ite_eq_right (fin_ne_mk (by omega)), mul_zero]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (fin_ne_mk (by omega)), mul_zero]
  · simp only [Pi.add_apply, stdBasis_apply]
    rcases (by omega : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ 3 ≤ r.val) with hr | hr | hr | hr
    · rw [ite_eq_left hr, ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (fin_ne_mk (by omega)),
        ite_eq_right (fin_ne_mk (by omega)), add_zero]
    · rw [ite_eq_right (by omega), ite_eq_left hr, ite_eq_right (by omega), ite_eq_left hj3,
        ite_eq_left (Fin.ext hr : r = ⟨1, by omega⟩),
        ite_eq_right (fin_ne_mk (by omega)), add_zero]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hr,
        ite_eq_left (Or.inr hj3), ite_eq_right (fin_ne_mk (by omega)),
        ite_eq_left (Fin.ext hr : r = ⟨2, by omega⟩), zero_add]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (fin_ne_mk (by omega)),
        ite_eq_right (fin_ne_mk (by omega)), add_zero]
  · simp only [Pi.smul_apply, smul_eq_mul, stdBasis_apply]
    rcases (by omega : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ 3 ≤ r.val) with hr | hr | hr | hr
    · rw [ite_eq_left hr, ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (fin_ne_mk (by omega)), mul_zero]
    · rw [ite_eq_right (by omega), ite_eq_left hr, ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (fin_ne_mk (by omega)), mul_zero]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hr, ite_eq_right (by omega),
        ite_eq_right (fin_ne_mk (by omega)), mul_zero]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      by_cases heq : r = ⟨j.val - 1, by omega⟩
      · have hjr : j.val = r.val + 1 := by have hv := congrArg Fin.val heq; simp at hv; omega
        rw [ite_eq_left hjr, ite_eq_left heq, mul_one]
      · have hjr : j.val ≠ r.val + 1 := fun h => heq (Fin.ext (by simp [h]))
        rw [ite_eq_right hjr, ite_eq_right heq, mul_zero]

private theorem coneR_sub_zero_isVertex {n : ℕ} {P : Set (Fin n → ℚ)} (hn : 3 ≤ n)
    (hsub : P ⊆ coneR n) (h0 : (0 : Fin n → ℚ) ∈ P) : IsVertex P 0 := by
  refine ⟨h0, Set.singleton_subset_iff.mpr h0, Or.inr ⟨fun _ => -1, 0, fun x hx => ?_, ?_⟩⟩
  · have hx0 := ((mem_coneR_iff hn _).mp (hsub hx)).1
    exact Finset.sum_nonpos fun i _ => by linarith [hx0 i]
  · ext x
    simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
    refine ⟨fun h => by subst h; exact ⟨h0, by simp⟩, fun ⟨hxP, hcx⟩ => ?_⟩
    have hx0 := ((mem_coneR_iff hn _).mp (hsub hxP)).1
    ext i
    have hle : ∀ j ∈ Finset.univ, (-1 : ℚ) * x j ≤ 0 := fun j _ => by linarith [hx0 j]
    have hge := Finset.sum_le_sum_of_subset_of_nonpos
      (Finset.subset_univ {i}) (fun j _ _ => hle j (Finset.mem_univ j))
    simp only [Finset.sum_singleton] at hge
    change ∑ j : Fin n, (-1 : ℚ) * x j = 0 at hcx
    change x i = 0
    linarith [hle i (Finset.mem_univ i)]

private theorem sum_split_3 {n : ℕ} (hn : 3 ≤ n) (f : Fin n → ℚ) :
    (∑ i : Fin n, f i) =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ +
        ∑ i : Fin n, if i.val < 3 then 0 else f i := by
  have h1 : ∀ i : Fin n, f i =
      (if i = ⟨0, by omega⟩ then f ⟨0, by omega⟩ else 0) +
      (if i = ⟨1, by omega⟩ then f ⟨1, by omega⟩ else 0) +
      (if i = ⟨2, by omega⟩ then f ⟨2, by omega⟩ else 0) +
      (if i.val < 3 then 0 else f i) := fun i => by
    by_cases h0 : i = ⟨0, by omega⟩
    · subst h0; dsimp only
      have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
      have h02 : (⟨0, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
      simp [h01, h02]
    · by_cases h1 : i = ⟨1, by omega⟩
      · subst h1; dsimp only
        have h10 : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        have h12 : (⟨1, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        simp [h10, h12]
      · by_cases h2 : i = ⟨2, by omega⟩
        · subst h2; dsimp only
          have h20 : (⟨2, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
          have h21 : (⟨2, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
          simp [h20, h21]
        · have hlt : ¬ (i.val < 3) := fun h => by
            rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ i.val = 2) with hv | hv | hv <;>
              [exact h0 (Fin.ext hv); exact h1 (Fin.ext hv); exact h2 (Fin.ext hv)]
          simp [h0, h1, h2, hlt]
  rw [Finset.sum_congr rfl fun i _ => h1 i,
    Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem tail_nonpos_eq_zero {n : ℕ} {x : Fin n → ℚ} (hx0 : ∀ i : Fin n, 0 ≤ x i) :
    (∑ i : Fin n, (if i.val < 3 then 0 else -1) * x i) ≤ 0 ∧
      ((∑ i : Fin n, (if i.val < 3 then 0 else -1) * x i) = 0 →
        ∀ i : Fin n, 3 ≤ i.val → x i = 0) := by
  refine ⟨Finset.sum_nonpos fun i _ => by split_ifs <;> linarith [hx0 i], fun hs i hi => ?_⟩
  by_contra hne
  have hpos : 0 < x i := lt_of_le_of_ne (hx0 i) (Ne.symm hne)
  have hnot : ¬ (i.val < 3) := by omega
  have hle : ∀ r ∈ Finset.univ, (if r.val < 3 then (0 : ℚ) else -1) * x r ≤ 0 := fun r _ => by
    split_ifs <;> linarith [hx0 r]
  have hlt := Finset.sum_lt_sum hle ⟨i, Finset.mem_univ i, by simp [hnot, hpos]⟩
  simp only [Finset.sum_const_zero] at hlt; linarith

private theorem erase_nonpos_eq_zero {n : ℕ} {x : Fin n → ℚ} (hx0 : ∀ i : Fin n, 0 ≤ x i)
    (k0 : Fin n) :
    (∑ i : Fin n, (if i = k0 then (0 : ℚ) else -1) * x i) ≤ 0 ∧
      ((∑ i : Fin n, (if i = k0 then (0 : ℚ) else -1) * x i) = 0 →
        ∀ i : Fin n, i ≠ k0 → x i = 0) := by
  refine ⟨Finset.sum_nonpos fun i _ => by split_ifs <;> linarith [hx0 i], fun hs i hik => ?_⟩
  by_contra hne
  have hpos : 0 < x i := lt_of_le_of_ne (hx0 i) (Ne.symm hne)
  have hle : ∀ r ∈ Finset.univ, (if r = k0 then (0 : ℚ) else -1) * x r ≤ 0 := fun r _ => by
    split_ifs <;> linarith [hx0 r]
  have hlt := Finset.sum_lt_sum hle ⟨i, Finset.mem_univ i, by simp [hik, hpos]⟩
  simp only [Finset.sum_const_zero] at hlt; linarith

private theorem piNM_col_vertex_and_edge0_of_cube {n m : ℕ} (hn : 3 ≤ n) (hm : n + 1 ≤ m)
    {P : Set (Fin n → ℚ)} (hP_cube : P ⊆ piCube n m) (hconv : Convex ℚ P) (h0 : 0 ∈ P)
    (hcol : ∀ j : Fin m, j.val ≤ n → piNMLM n m (stdBasis j) ∈ P)
    (j : Fin m) (hj : j.val ≤ n) :
    IsVertex P (piNMLM n m (stdBasis j)) ∧ IsEdgeDir P (piNMLM n m (stdBasis j)) := by
  have hsub : P ⊆ coneR n := Set.Subset.trans hP_cube (piCube_sub_coneR hn hm)
  let u := piNMLM n m (stdBasis j)
  have huP : u ∈ P := hcol j hj
  have hne0 : u ≠ 0 := piNM_col_ne_zero hn hm hj
  have hV_from : ∀ (cv : Fin n → ℚ) (δ : ℚ), (∀ x ∈ P, cv ⬝ᵥ x ≤ δ) → cv ⬝ᵥ u = δ →
      (∀ x ∈ P, cv ⬝ᵥ x = δ → x = u) → IsVertex P u := fun cv δ hle heq huniq =>
    ⟨huP, Set.singleton_subset_iff.mpr huP, Or.inr ⟨cv, δ, hle, by
      ext x; simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
      exact ⟨fun h => by subst h; exact ⟨huP, heq⟩, fun ⟨hxP, hcx⟩ => huniq x hxP hcx⟩⟩⟩
  have hface_line : ∀ c : Fin n → ℚ, (∀ x ∈ P, c ⬝ᵥ x ≤ 0) → c ⬝ᵥ u = 0 →
      (∀ x ∈ P, c ⬝ᵥ x = 0 → ∃ t : ℚ, 0 ≤ t ∧ t ≤ 1 ∧ x = t • u) →
      IsFace P (convexHull ℚ {u, 0}) := fun c hc_le hcu hline => by
    have hmem : ∀ y ∈ ({u, 0} : Set (Fin n → ℚ)), y ∈ P := fun y hy => by
      rcases hy with rfl | rfl <;> assumption
    refine ⟨convexHull_min hmem hconv, Or.inr ⟨c, 0, hc_le, ?_⟩⟩
    ext x; simp only [Set.mem_ofPred_eq]
    constructor
    · intro hx
      refine ⟨convexHull_min hmem hconv hx, ?_⟩
      let ψ : (Fin n → ℚ) →ₗ[ℚ] ℚ :=
        { toFun := fun z => c ⬝ᵥ z
          map_add' := fun a b => dotProduct_add c a b
          map_smul' := fun r a => by simp [dotProduct_smul] }
      change x ∈ ψ ⁻¹' {0}
      refine convexHull_min (fun y hy => ?_) ((convex_singleton 0).linear_preimage ψ) hx
      rcases hy with rfl | rfl <;> [exact hcu; (change c ⬝ᵥ 0 = 0; simp)]
    · rintro ⟨hxP, hcx⟩
      rcases hline x hxP hcx with ⟨t, ht0, ht1, rfl⟩
      rw [show t • u = t • u + (1 - t) • (0 : Fin n → ℚ) by simp]
      exact (convex_convexHull ℚ _) (subset_convexHull ℚ _ (by simp))
        (subset_convexHull ℚ _ (by simp)) ht0 (sub_nonneg.mpr ht1) (by ring)
  have hev := piNM_col_eval_cases hn hm hj
  have hvf : IsVertex P u ∧ IsFace P (convexHull ℚ {u, 0}) := by
    by_cases hj0 : j.val = 0
    · have hu_eq : u = (2 : ℚ) • stdBasis ⟨0, by omega⟩ := hev.1 hj0
      let ce : Fin n → ℚ := fun i => if i = ⟨0, by omega⟩ then 0 else -1
      let cv : Fin n → ℚ := fun i =>
        if i.val = 0 then 1 else if i.val = 1 then -1 else if i.val = 2 then -2 else -1
      have hsp_fn : ∀ x : Fin n → ℚ, cv ⬝ᵥ x =
          x ⟨0, by omega⟩ - x ⟨1, by omega⟩ - 2 * x ⟨2, by omega⟩ +
            ∑ i : Fin n, (if i.val < 3 then (0 : ℚ) else -1) * x i := fun x => by
        change (∑ i : Fin n, cv i * x i) = _
        have htail_sp : (∑ i : Fin n, if i.val < 3 then 0 else cv i * x i) =
            ∑ i : Fin n, (if i.val < 3 then (0 : ℚ) else -1) * x i :=
          Finset.sum_congr rfl fun i _ => by
            by_cases hi : i.val < 3
            · simp [hi]
            · simp [hi, cv, show i.val ≠ 0 by omega, show i.val ≠ 1 by omega,
                show i.val ≠ 2 by omega]
        rw [sum_split_3 hn, htail_sp]; simp [cv]; ring
      have hV : IsVertex P u := hV_from cv 2 (fun x hx => by
        obtain ⟨hx0, _⟩ := (mem_coneR_iff hn _).mp (hsub hx)
        have hb := piCube_sharp_bounds hn hm (hP_cube hx)
        rw [hsp_fn x]
        linarith [hb.1, hx0 ⟨1, by omega⟩, hx0 ⟨2, by omega⟩, (tail_nonpos_eq_zero hx0).1]) (by
          rw [hu_eq, dotProduct_smul, dotProduct_stdBasis]
          simp [cv]) (fun x hx hcx => by
          obtain ⟨hx0, _⟩ := (mem_coneR_iff hn _).mp (hsub hx)
          have hb := piCube_sharp_bounds hn hm (hP_cube hx)
          rw [hsp_fn x] at hcx
          have ht := tail_nonpos_eq_zero hx0
          have hx1 : x ⟨1, by omega⟩ = 0 := by linarith [hb.1, hx0 ⟨1, by omega⟩, hx0 ⟨2, by omega⟩, ht.1]
          have hx2 : x ⟨2, by omega⟩ = 0 := by linarith [hb.1, hx0 ⟨1, by omega⟩, hx0 ⟨2, by omega⟩, ht.1]
          have hts : (∑ i : Fin n, (if i.val < 3 then (0 : ℚ) else -1) * x i) = 0 := by
            linarith [hb.1, hx0 ⟨1, by omega⟩, hx0 ⟨2, by omega⟩]
          have hx0_2 : x ⟨0, by omega⟩ = 2 := by linarith [hb.1]
          ext i
          rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ 3 ≤ i.val) with hi | hi | hi | hi
          · have : i = ⟨0, by omega⟩ := Fin.ext hi
            rw [this, hu_eq]; simp [stdBasis_apply, hx0_2]
          · have : i = ⟨1, by omega⟩ := Fin.ext hi
            rw [this, hu_eq]; simp [stdBasis_apply, hx1, show (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩
              from Fin.ne_of_val_ne (by dsimp; omega)]
          · have : i = ⟨2, by omega⟩ := Fin.ext hi
            rw [this, hu_eq]; simp [stdBasis_apply, hx2, show (⟨2, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩
              from Fin.ne_of_val_ne (by dsimp; omega)]
          · rw [hu_eq, Pi.smul_apply, smul_eq_mul, stdBasis_apply]
            simp [show i ≠ ⟨0, by omega⟩ from Fin.ne_of_val_ne (by dsimp; omega), ht.2 hts i hi])
      have hF : IsFace P (convexHull ℚ {u, 0}) := hface_line ce (fun x hx =>
        (erase_nonpos_eq_zero ((mem_coneR_iff hn _).mp (hsub hx)).1 ⟨0, by omega⟩).1) (by
          rw [hu_eq, dotProduct_smul, dotProduct_stdBasis]; simp [ce]) (fun x hx hcx => by
          obtain ⟨hx0, _⟩ := (mem_coneR_iff hn _).mp (hsub hx)
          have hb := piCube_sharp_bounds hn hm (hP_cube hx)
          have hz := (erase_nonpos_eq_zero hx0 ⟨0, by omega⟩).2 hcx
          have hx2 : x ⟨2, by omega⟩ = 0 := hz _ (Fin.ne_of_val_ne (by dsimp; omega))
          have hx0_le : x ⟨0, by omega⟩ ≤ 2 := by linarith [hb.1]
          refine ⟨x ⟨0, by omega⟩ / 2, by linarith [hx0 ⟨0, by omega⟩], by linarith, ?_⟩
          ext i; by_cases hi0 : i = ⟨0, by omega⟩
          · subst hi0; rw [hu_eq]; simp [stdBasis_apply]
          · rw [hz i hi0, hu_eq]; simp [stdBasis_apply, hi0])
      exact ⟨hV, hF⟩
    · by_cases hj1 : j.val = 1
      · have hu_eq : u = stdBasis ⟨0, by omega⟩ + stdBasis ⟨2, by omega⟩ := hev.2.1 hj1
        let ce : Fin n → ℚ := fun i =>
          if i.val = 0 then -1 else if i.val = 1 then -2 else if i.val = 2 then 1 else -1
        let cv : Fin n → ℚ := fun i =>
          if i.val = 0 then -1 else if i.val = 1 then -3 else if i.val = 2 then 2 else -1
        have hcv_fn : ∀ x : Fin n → ℚ, cv ⬝ᵥ x =
            -x ⟨0, by omega⟩ - 3 * x ⟨1, by omega⟩ + 2 * x ⟨2, by omega⟩ +
              ∑ i : Fin n, (if i.val < 3 then (0 : ℚ) else -1) * x i := fun x => by
          change (∑ i : Fin n, cv i * x i) = _
          have htail_sp : (∑ i : Fin n, if i.val < 3 then 0 else cv i * x i) =
              ∑ i : Fin n, (if i.val < 3 then (0 : ℚ) else -1) * x i :=
            Finset.sum_congr rfl fun i _ => by
              by_cases hi : i.val < 3
              · simp [hi]
              · simp [hi, cv, show i.val ≠ 0 by omega, show i.val ≠ 1 by omega,
                  show i.val ≠ 2 by omega]
          rw [sum_split_3 hn, htail_sp]; simp [cv]; ring
        have hce_fn : ∀ x : Fin n → ℚ, ce ⬝ᵥ x =
            x ⟨2, by omega⟩ - x ⟨0, by omega⟩ - 2 * x ⟨1, by omega⟩ +
              ∑ i : Fin n, (if i.val < 3 then (0 : ℚ) else -1) * x i := fun x => by
          change (∑ i : Fin n, ce i * x i) = _
          have htail_sp : (∑ i : Fin n, if i.val < 3 then 0 else ce i * x i) =
              ∑ i : Fin n, (if i.val < 3 then (0 : ℚ) else -1) * x i :=
            Finset.sum_congr rfl fun i _ => by
              by_cases hi : i.val < 3
              · simp [hi]
              · simp [hi, ce, show i.val ≠ 0 by omega, show i.val ≠ 1 by omega,
                  show i.val ≠ 2 by omega]
          rw [sum_split_3 hn, htail_sp]; simp [ce]; ring
        have hV : IsVertex P u := hV_from cv 1 (fun x hx => by
          obtain ⟨hx0, hx2⟩ := (mem_coneR_iff hn _).mp (hsub hx)
          have hb := piCube_sharp_bounds hn hm (hP_cube hx)
          rw [hcv_fn x]
          linarith [hb.2.2.1, hx0 ⟨1, by omega⟩, (tail_nonpos_eq_zero hx0).1]) (by
            rw [hu_eq, dotProduct_add, dotProduct_stdBasis, dotProduct_stdBasis]; simp [cv]; norm_num)
          (fun x hx hcx => by
            obtain ⟨hx0, hx2⟩ := (mem_coneR_iff hn _).mp (hsub hx)
            have hb := piCube_sharp_bounds hn hm (hP_cube hx)
            rw [hcv_fn x] at hcx
            have ht := tail_nonpos_eq_zero hx0
            have hx1 : x ⟨1, by omega⟩ = 0 := by linarith [hb.2.2.1, hx0 ⟨1, by omega⟩, ht.1]
            have hx2_eq : x ⟨2, by omega⟩ = 1 := by linarith [hb.2.2.1, ht.1]
            have hx0_eq : x ⟨0, by omega⟩ = 1 := by linarith [hb.2.2.1, ht.1]
            have hts : (∑ i : Fin n, (if i.val < 3 then (0 : ℚ) else -1) * x i) = 0 := by
              linarith [hb.2.2.1, ht.1]
            ext i
            rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ 3 ≤ i.val) with hi | hi | hi | hi
            · have : i = ⟨0, by omega⟩ := Fin.ext hi
              rw [this, hu_eq]; simp [stdBasis_apply, hx0_eq,
                show (⟨0, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ from Fin.ne_of_val_ne (by dsimp; omega)]
            · have : i = ⟨1, by omega⟩ := Fin.ext hi
              rw [this, hu_eq]; simp [stdBasis_apply, hx1,
                show (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ from Fin.ne_of_val_ne (by dsimp; omega),
                show (⟨1, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ from Fin.ne_of_val_ne (by dsimp; omega)]
            · have : i = ⟨2, by omega⟩ := Fin.ext hi
              rw [this, hu_eq]; simp [stdBasis_apply, hx2_eq,
                show (⟨2, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ from Fin.ne_of_val_ne (by dsimp; omega)]
            · rw [hu_eq, Pi.add_apply, stdBasis_apply, stdBasis_apply]
              simp [show i ≠ ⟨0, by omega⟩ from Fin.ne_of_val_ne (by dsimp; omega),
                show i ≠ ⟨2, by omega⟩ from Fin.ne_of_val_ne (by dsimp; omega), ht.2 hts i hi])
        have hF : IsFace P (convexHull ℚ {u, 0}) := hface_line ce (fun x hx => by
          obtain ⟨hx0, hx2⟩ := (mem_coneR_iff hn _).mp (hsub hx)
          rw [hce_fn x]
          linarith [hx0 ⟨1, by omega⟩, (tail_nonpos_eq_zero hx0).1]) (by
            rw [hu_eq, dotProduct_add, dotProduct_stdBasis, dotProduct_stdBasis]; simp [ce])
          (fun x hx hcx => by
            obtain ⟨hx0, hx2⟩ := (mem_coneR_iff hn _).mp (hsub hx)
            have hb := piCube_sharp_bounds hn hm (hP_cube hx)
            rw [hce_fn x] at hcx
            have ht := tail_nonpos_eq_zero hx0
            have hx1 : x ⟨1, by omega⟩ = 0 := by linarith [ht.1, hx0 ⟨1, by omega⟩]
            have hts : (∑ i : Fin n, (if i.val < 3 then (0 : ℚ) else -1) * x i) = 0 := by
              linarith [ht.1, hx0 ⟨1, by omega⟩]
            have hx02 : x ⟨0, by omega⟩ = x ⟨2, by omega⟩ := by linarith
            refine ⟨x ⟨2, by omega⟩, hx0 ⟨2, by omega⟩, by linarith [hb.2.2.1], ?_⟩
            ext i
            rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ 3 ≤ i.val) with hi | hi | hi | hi
            · have : i = ⟨0, by omega⟩ := Fin.ext hi
              rw [this, hu_eq]; simp [stdBasis_apply, hx02,
                show (⟨0, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ from Fin.ne_of_val_ne (by dsimp; omega)]
            · have : i = ⟨1, by omega⟩ := Fin.ext hi
              rw [this, hu_eq]; simp [stdBasis_apply, hx1,
                show (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ from Fin.ne_of_val_ne (by dsimp; omega),
                show (⟨1, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ from Fin.ne_of_val_ne (by dsimp; omega)]
            · have : i = ⟨2, by omega⟩ := Fin.ext hi
              rw [this, hu_eq]; simp [stdBasis_apply,
                show (⟨2, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ from Fin.ne_of_val_ne (by dsimp; omega)]
            · rw [hu_eq, Pi.smul_apply, Pi.add_apply, smul_eq_mul, stdBasis_apply, stdBasis_apply]
              simp [show i ≠ ⟨0, by omega⟩ from Fin.ne_of_val_ne (by dsimp; omega),
                show i ≠ ⟨2, by omega⟩ from Fin.ne_of_val_ne (by dsimp; omega), ht.2 hts i hi])
        exact ⟨hV, hF⟩
      · by_cases hj2 : j.val = 2
        · have hu_eq : u = (2 : ℚ) • stdBasis ⟨1, by omega⟩ := hev.2.2.1 hj2
          let ce : Fin n → ℚ := fun i => if i = ⟨1, by omega⟩ then 0 else -1
          let cv : Fin n → ℚ := fun i =>
            if i.val = 0 then -1 else if i.val = 1 then 1 else if i.val = 2 then -2 else -1
          have hcv_fn : ∀ x : Fin n → ℚ, cv ⬝ᵥ x =
              x ⟨1, by omega⟩ - x ⟨0, by omega⟩ - 2 * x ⟨2, by omega⟩ +
                ∑ i : Fin n, (if i.val < 3 then (0 : ℚ) else -1) * x i := fun x => by
            change (∑ i : Fin n, cv i * x i) = _
            have htail_sp : (∑ i : Fin n, if i.val < 3 then 0 else cv i * x i) =
                ∑ i : Fin n, (if i.val < 3 then (0 : ℚ) else -1) * x i :=
              Finset.sum_congr rfl fun i _ => by
                by_cases hi : i.val < 3
                · simp [hi]
                · simp [hi, cv, show i.val ≠ 0 by omega, show i.val ≠ 1 by omega,
                    show i.val ≠ 2 by omega]
            rw [sum_split_3 hn, htail_sp]; simp [cv]; ring
          have hV : IsVertex P u := hV_from cv 2 (fun x hx => by
            obtain ⟨hx0, _⟩ := (mem_coneR_iff hn _).mp (hsub hx)
            have hb := piCube_sharp_bounds hn hm (hP_cube hx)
            rw [hcv_fn x]
            linarith [hb.2.1, hx0 ⟨0, by omega⟩, hx0 ⟨2, by omega⟩, (tail_nonpos_eq_zero hx0).1])
            (by rw [hu_eq, dotProduct_smul, dotProduct_stdBasis]; simp [cv])
            (fun x hx hcx => by
            obtain ⟨hx0, _⟩ := (mem_coneR_iff hn _).mp (hsub hx)
            have hb := piCube_sharp_bounds hn hm (hP_cube hx)
            rw [hcv_fn x] at hcx
            have ht := tail_nonpos_eq_zero hx0
            have hx0_eq : x ⟨0, by omega⟩ = 0 := by
              linarith [hb.2.1, hx0 ⟨0, by omega⟩, hx0 ⟨2, by omega⟩, ht.1]
            have hx2_eq : x ⟨2, by omega⟩ = 0 := by
              linarith [hb.2.1, hx0 ⟨0, by omega⟩, hx0 ⟨2, by omega⟩, ht.1]
            have hts : (∑ i : Fin n, (if i.val < 3 then (0 : ℚ) else -1) * x i) = 0 := by
              linarith [hb.2.1, hx0 ⟨0, by omega⟩, hx0 ⟨2, by omega⟩]
            have hx1_2 : x ⟨1, by omega⟩ = 2 := by
              linarith [hb.2.1, hx0 ⟨0, by omega⟩, hx0 ⟨2, by omega⟩, ht.1]
            ext i
            rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ 3 ≤ i.val) with hi | hi | hi | hi
            · have : i = ⟨0, by omega⟩ := Fin.ext hi
              rw [this, hu_eq]; simp [stdBasis_apply, hx0_eq,
                show (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ from Fin.ne_of_val_ne (by dsimp; omega)]
            · have : i = ⟨1, by omega⟩ := Fin.ext hi
              rw [this, hu_eq]; simp [stdBasis_apply, hx1_2]
            · have : i = ⟨2, by omega⟩ := Fin.ext hi
              rw [this, hu_eq]; simp [stdBasis_apply, hx2_eq,
                show (⟨2, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ from Fin.ne_of_val_ne (by dsimp; omega)]
            · rw [hu_eq, Pi.smul_apply, smul_eq_mul, stdBasis_apply]
              simp [show i ≠ ⟨1, by omega⟩ from Fin.ne_of_val_ne (by dsimp; omega), ht.2 hts i hi])
          have hF : IsFace P (convexHull ℚ {u, 0}) := hface_line ce (fun x hx =>
            (erase_nonpos_eq_zero ((mem_coneR_iff hn _).mp (hsub hx)).1 ⟨1, by omega⟩).1) (by
              rw [hu_eq, dotProduct_smul, dotProduct_stdBasis]; simp [ce]) (fun x hx hcx => by
              obtain ⟨hx0, _⟩ := (mem_coneR_iff hn _).mp (hsub hx)
              have hb := piCube_sharp_bounds hn hm (hP_cube hx)
              have hz := (erase_nonpos_eq_zero hx0 ⟨1, by omega⟩).2 hcx
              have hx2 : x ⟨2, by omega⟩ = 0 := hz _ (Fin.ne_of_val_ne (by dsimp; omega))
              refine ⟨x ⟨1, by omega⟩ / 2, by linarith [hx0 ⟨1, by omega⟩], by linarith [hb.2.1], ?_⟩
              ext i; by_cases hi1 : i = ⟨1, by omega⟩
              · subst hi1; rw [hu_eq]; simp [stdBasis_apply]
              · rw [hz i hi1, hu_eq]; simp [stdBasis_apply, hi1])
          exact ⟨hV, hF⟩
        · by_cases hj3 : j.val = 3
          · have hu_eq : u = stdBasis ⟨1, by omega⟩ + stdBasis ⟨2, by omega⟩ := hev.2.2.2.1 hj3
            let ce : Fin n → ℚ := fun i =>
              if i.val = 0 then -2 else if i.val = 1 then -1 else if i.val = 2 then 1 else -1
            let cv : Fin n → ℚ := fun i =>
              if i.val = 0 then -3 else if i.val = 1 then -1 else if i.val = 2 then 2 else -1
            have hcv_fn : ∀ x : Fin n → ℚ, cv ⬝ᵥ x =
                -3 * x ⟨0, by omega⟩ - x ⟨1, by omega⟩ + 2 * x ⟨2, by omega⟩ +
                  ∑ i : Fin n, (if i.val < 3 then (0 : ℚ) else -1) * x i := fun x => by
              change (∑ i : Fin n, cv i * x i) = _
              have htail_sp : (∑ i : Fin n, if i.val < 3 then 0 else cv i * x i) =
                  ∑ i : Fin n, (if i.val < 3 then (0 : ℚ) else -1) * x i :=
                Finset.sum_congr rfl fun i _ => by
                  by_cases hi : i.val < 3
                  · simp [hi]
                  · simp [hi, cv, show i.val ≠ 0 by omega, show i.val ≠ 1 by omega,
                      show i.val ≠ 2 by omega]
              rw [sum_split_3 hn, htail_sp]; simp [cv]; ring
            have hce_fn : ∀ x : Fin n → ℚ, ce ⬝ᵥ x =
                x ⟨2, by omega⟩ - 2 * x ⟨0, by omega⟩ - x ⟨1, by omega⟩ +
                  ∑ i : Fin n, (if i.val < 3 then (0 : ℚ) else -1) * x i := fun x => by
              change (∑ i : Fin n, ce i * x i) = _
              have htail_sp : (∑ i : Fin n, if i.val < 3 then 0 else ce i * x i) =
                  ∑ i : Fin n, (if i.val < 3 then (0 : ℚ) else -1) * x i :=
                Finset.sum_congr rfl fun i _ => by
                  by_cases hi : i.val < 3
                  · simp [hi]
                  · simp [hi, ce, show i.val ≠ 0 by omega, show i.val ≠ 1 by omega,
                      show i.val ≠ 2 by omega]
              rw [sum_split_3 hn, htail_sp]; simp [ce]; ring
            have hV : IsVertex P u := hV_from cv 1 (fun x hx => by
              obtain ⟨hx0, hx2⟩ := (mem_coneR_iff hn _).mp (hsub hx)
              have hb := piCube_sharp_bounds hn hm (hP_cube hx)
              rw [hcv_fn x]
              linarith [hb.2.2.2.1, hx0 ⟨0, by omega⟩, (tail_nonpos_eq_zero hx0).1]) (by
                rw [hu_eq, dotProduct_add, dotProduct_stdBasis, dotProduct_stdBasis]
                simp [cv]; norm_num)
              (fun x hx hcx => by
                obtain ⟨hx0, hx2⟩ := (mem_coneR_iff hn _).mp (hsub hx)
                have hb := piCube_sharp_bounds hn hm (hP_cube hx)
                rw [hcv_fn x] at hcx
                have ht := tail_nonpos_eq_zero hx0
                have hx0_eq : x ⟨0, by omega⟩ = 0 := by linarith [hb.2.2.2.1, hx0 ⟨0, by omega⟩, ht.1]
                have hx2_eq : x ⟨2, by omega⟩ = 1 := by linarith [hb.2.2.2.1, ht.1]
                have hx1_eq : x ⟨1, by omega⟩ = 1 := by linarith [hb.2.2.2.1, ht.1]
                have hts : (∑ i : Fin n, (if i.val < 3 then (0 : ℚ) else -1) * x i) = 0 := by
                  linarith [hb.2.2.2.1, ht.1]
                ext i
                rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ 3 ≤ i.val) with hi | hi | hi | hi
                · have : i = ⟨0, by omega⟩ := Fin.ext hi
                  rw [this, hu_eq]; simp [stdBasis_apply, hx0_eq,
                    show (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ from Fin.ne_of_val_ne (by dsimp; omega),
                    show (⟨0, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ from Fin.ne_of_val_ne (by dsimp; omega)]
                · have : i = ⟨1, by omega⟩ := Fin.ext hi
                  rw [this, hu_eq]; simp [stdBasis_apply, hx1_eq,
                    show (⟨1, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ from Fin.ne_of_val_ne (by dsimp; omega)]
                · have : i = ⟨2, by omega⟩ := Fin.ext hi
                  rw [this, hu_eq]; simp [stdBasis_apply, hx2_eq,
                    show (⟨2, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ from Fin.ne_of_val_ne (by dsimp; omega)]
                · rw [hu_eq, Pi.add_apply, stdBasis_apply, stdBasis_apply]
                  simp [show i ≠ ⟨1, by omega⟩ from Fin.ne_of_val_ne (by dsimp; omega),
                    show i ≠ ⟨2, by omega⟩ from Fin.ne_of_val_ne (by dsimp; omega), ht.2 hts i hi])
            have hF : IsFace P (convexHull ℚ {u, 0}) := hface_line ce (fun x hx => by
              obtain ⟨hx0, hx2⟩ := (mem_coneR_iff hn _).mp (hsub hx)
              rw [hce_fn x]
              linarith [hx0 ⟨0, by omega⟩, (tail_nonpos_eq_zero hx0).1]) (by
                rw [hu_eq, dotProduct_add, dotProduct_stdBasis, dotProduct_stdBasis]
                simp [ce])
              (fun x hx hcx => by
                obtain ⟨hx0, hx2⟩ := (mem_coneR_iff hn _).mp (hsub hx)
                have hb := piCube_sharp_bounds hn hm (hP_cube hx)
                rw [hce_fn x] at hcx
                have ht := tail_nonpos_eq_zero hx0
                have hx0_eq : x ⟨0, by omega⟩ = 0 := by linarith [ht.1, hx0 ⟨0, by omega⟩]
                have hts : (∑ i : Fin n, (if i.val < 3 then (0 : ℚ) else -1) * x i) = 0 := by
                  linarith [ht.1, hx0 ⟨0, by omega⟩]
                have hx12 : x ⟨1, by omega⟩ = x ⟨2, by omega⟩ := by linarith
                refine ⟨x ⟨2, by omega⟩, hx0 ⟨2, by omega⟩, by linarith [hb.2.2.2.1], ?_⟩
                ext i
                rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ 3 ≤ i.val) with hi | hi | hi | hi
                · have : i = ⟨0, by omega⟩ := Fin.ext hi
                  rw [this, hu_eq]; simp [stdBasis_apply, hx0_eq,
                    show (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ from Fin.ne_of_val_ne (by dsimp; omega),
                    show (⟨0, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ from Fin.ne_of_val_ne (by dsimp; omega)]
                · have : i = ⟨1, by omega⟩ := Fin.ext hi
                  rw [this, hu_eq]; simp [stdBasis_apply, hx12,
                    show (⟨1, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ from Fin.ne_of_val_ne (by dsimp; omega)]
                · have : i = ⟨2, by omega⟩ := Fin.ext hi
                  rw [this, hu_eq]; simp [stdBasis_apply,
                    show (⟨2, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ from Fin.ne_of_val_ne (by dsimp; omega)]
                · rw [hu_eq, Pi.smul_apply, Pi.add_apply, smul_eq_mul, stdBasis_apply, stdBasis_apply]
                  simp [show i ≠ ⟨1, by omega⟩ from Fin.ne_of_val_ne (by dsimp; omega),
                    show i ≠ ⟨2, by omega⟩ from Fin.ne_of_val_ne (by dsimp; omega), ht.2 hts i hi])
            exact ⟨hV, hF⟩
          · have hj4 : 4 ≤ j.val := by omega
            let i0 : Fin n := ⟨j.val - 1, by omega⟩
            have hi0 : 3 ≤ i0.val := by dsimp [i0]; omega
            have hu_eq : u = (2 : ℚ) • stdBasis i0 := hev.2.2.2.2 hj4
            let ce : Fin n → ℚ := fun i => if i = i0 then 0 else -1
            let cv : Fin n → ℚ := fun i => if i = i0 then 1 else -1
            have hcv_fn : ∀ x : Fin n → ℚ, cv ⬝ᵥ x =
                x i0 + ∑ i : Fin n, (if i = i0 then (0 : ℚ) else -1) * x i := fun x => by
              change (∑ i : Fin n, cv i * x i) = _
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
              have htail_eq : ∑ i ∈ Finset.univ.erase i0, cv i * x i =
                  ∑ i : Fin n, (if i = i0 then (0 : ℚ) else -1) * x i := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
                simp only [↓reduceIte, zero_mul, zero_add]
                exact Finset.sum_congr rfl fun i hi => by
                  simp [cv, (Finset.mem_erase.mp hi).1]
              rw [htail_eq]; simp [cv]
            have hV : IsVertex P u := hV_from cv 2 (fun x hx => by
              obtain ⟨hx0, _⟩ := (mem_coneR_iff hn _).mp (hsub hx)
              have hb := piCube_sharp_bounds hn hm (hP_cube hx)
              rw [hcv_fn x]
              linarith [hb.2.2.2.2 i0 hi0, (erase_nonpos_eq_zero hx0 i0).1]) (by
                rw [hu_eq, dotProduct_smul, dotProduct_stdBasis]; simp [cv])
              (fun x hx hcx => by
              obtain ⟨hx0, _⟩ := (mem_coneR_iff hn _).mp (hsub hx)
              have hb := piCube_sharp_bounds hn hm (hP_cube hx)
              rw [hcv_fn x] at hcx
              have ht := erase_nonpos_eq_zero hx0 i0
              have hxi0 : x i0 = 2 := by linarith [hb.2.2.2.2 i0 hi0, ht.1]
              have hts : (∑ i : Fin n, (if i = i0 then (0 : ℚ) else -1) * x i) = 0 := by
                linarith [hb.2.2.2.2 i0 hi0]
              ext i; by_cases hii : i = i0
              · subst hii; rw [hu_eq]; simp [stdBasis_apply, hxi0]
              · rw [ht.2 hts i hii, hu_eq]; simp [stdBasis_apply, hii])
            have hF : IsFace P (convexHull ℚ {u, 0}) := hface_line ce (fun x hx =>
              (erase_nonpos_eq_zero ((mem_coneR_iff hn _).mp (hsub hx)).1 i0).1) (by
                rw [hu_eq, dotProduct_smul, dotProduct_stdBasis]; simp [ce]) (fun x hx hcx => by
                obtain ⟨hx0, _⟩ := (mem_coneR_iff hn _).mp (hsub hx)
                have hb := piCube_sharp_bounds hn hm (hP_cube hx)
                have hz := (erase_nonpos_eq_zero hx0 i0).2 hcx
                refine ⟨x i0 / 2, by linarith [hx0 i0], by linarith [hb.2.2.2.2 i0 hi0], ?_⟩
                ext i; by_cases hii : i = i0
                · subst hii; rw [hu_eq]; simp [stdBasis_apply]
                · rw [hz i hii, hu_eq]; simp [stdBasis_apply, hii])
            exact ⟨hV, hF⟩
  exact ⟨hvf.1, hne0, Or.inr ⟨u, 0, ⟨hne0, hvf.1, coneR_sub_zero_isVertex hn hsub h0, hvf.2⟩,
    1, one_ne_zero, by simp [u]⟩⟩

/-- `0` is a vertex of `piCube n m` (`3 ≤ n`, `n + 1 ≤ m`). -/
theorem piCube_zero_isVertex {n m : ℕ} (hn : 3 ≤ n) (hm : n + 1 ≤ m) :
    IsVertex (piCube n m) 0 :=
  coneR_sub_zero_isVertex hn (piCube_sub_coneR hn hm)
    ⟨0, fun _ => ⟨le_rfl, zero_le_one⟩, map_zero _⟩

/-- Every `piNMLM n m (stdBasis j)` (`j ≤ n`) is a vertex and edge direction of `piCube n m`. -/
theorem piCube_col_isVertex_and_isEdgeDir {n m : ℕ} (hn : 3 ≤ n) (hm : n + 1 ≤ m)
    (j : Fin m) (hj : j.val ≤ n) :
    IsVertex (piCube n m) (piNMLM n m (stdBasis j)) ∧
      IsEdgeDir (piCube n m) (piNMLM n m (stdBasis j)) :=
  piNM_col_vertex_and_edge0_of_cube hn hm Set.Subset.rfl (piCube_convex hn hm)
    ⟨0, fun _ => ⟨le_rfl, zero_le_one⟩, map_zero _⟩
    (fun k _ => ⟨stdBasis k, fun i => by rw [stdBasis_apply]; split_ifs <;> norm_num, rfl⟩)
    j hj

/-- `0` is a vertex of `polyP n` (`3 ≤ n`). -/
theorem polyP_zero_isVertex {n : ℕ} (hn : 3 ≤ n) : IsVertex (polyP n) 0 :=
  coneR_sub_zero_isVertex hn (Set.Subset.trans (polyP_sub_piCube hn (le_refl (n + 1)))
    (piCube_sub_coneR hn (le_refl (n + 1)))) (by
      rw [← piNM_unitSimplex_eq hn (le_refl (n + 1))]
      exact ⟨0, ⟨fun _ => le_rfl, by simp⟩, map_zero _⟩)

/-- Every `piNMLM n m (stdBasis j)` (`j ≤ n`) is a vertex and edge direction of `polyP n`. -/
theorem polyP_col_isVertex_and_isEdgeDir {n m : ℕ} (hn : 3 ≤ n) (hm : n + 1 ≤ m)
    (j : Fin m) (hj : j.val ≤ n) :
    IsVertex (polyP n) (piNMLM n m (stdBasis j)) ∧
      IsEdgeDir (polyP n) (piNMLM n m (stdBasis j)) :=
  piNM_col_vertex_and_edge0_of_cube hn hm (polyP_sub_piCube hn hm) (polyP_convex hn) (by
    rw [← piNM_unitSimplex_eq hn hm]
    exact ⟨0, ⟨fun _ => le_rfl, by simp⟩, map_zero _⟩) (fun k _ => by
    rw [← piNM_unitSimplex_eq hn hm]
    exact ⟨stdBasis k, ⟨fun i => by rw [stdBasis_apply]; split_ifs <;> norm_num,
      by simp [stdBasis_apply]⟩, rfl⟩) j hj

/-- Columns `0..n` of `piNM n m` are pairwise distinct (`3 ≤ n`, `n + 1 ≤ m`). -/
theorem piNM_col_inj {n m : ℕ} (hn : 3 ≤ n) (hm : n + 1 ≤ m) {j k : Fin m}
    (hj : j.val ≤ n) (hk : k.val ≤ n)
    (heq : piNMLM n m (stdBasis j) = piNMLM n m (stdBasis k)) : j = k := by
  have hjc := piNM_col_eval_cases hn hm hj
  have hkc := piNM_col_eval_cases hn hm hk
  by_contra hne
  have h0123 : ∀ a : Fin m, a.val ≤ n →
      (a.val = 0 ↔ (piNMLM n m (stdBasis a)) ⟨0, by omega⟩ = 2) ∧
      (a.val = 1 ↔ (piNMLM n m (stdBasis a)) ⟨0, by omega⟩ = 1) ∧
      (a.val = 2 ↔ (piNMLM n m (stdBasis a)) ⟨1, by omega⟩ = 2) ∧
      (a.val = 3 ↔ (piNMLM n m (stdBasis a)) ⟨1, by omega⟩ = 1) := fun a ha => by
    have hac := piNM_col_eval_cases hn hm ha
    rcases (by omega : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 ∨ 4 ≤ a.val) with
      h | h | h | h | h
    · rw [hac.1 h]; simp [h, stdBasis_apply]
    · rw [hac.2.1 h]; simp [h, stdBasis_apply]
    · rw [hac.2.2.1 h]; simp [h, stdBasis_apply]
    · rw [hac.2.2.2.1 h]; simp [h, stdBasis_apply]
    · rw [hac.2.2.2.2 h]; simp only [Pi.smul_apply, smul_eq_mul, stdBasis_apply]
      have h0a : (⟨0, by omega⟩ : Fin n) ≠ ⟨a.val - 1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
      have h1a : (⟨1, by omega⟩ : Fin n) ≠ ⟨a.val - 1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
      simp [h0a, h1a, show a.val ≠ 0 by omega, show a.val ≠ 1 by omega,
        show a.val ≠ 2 by omega, show a.val ≠ 3 by omega]
  have hdj := h0123 j hj
  have hdk := h0123 k hk
  rw [heq] at hdj
  have hj0 : j.val = 0 ↔ k.val = 0 := hdj.1.trans hdk.1.symm
  have hj1 : j.val = 1 ↔ k.val = 1 := hdj.2.1.trans hdk.2.1.symm
  have hj2 : j.val = 2 ↔ k.val = 2 := hdj.2.2.1.trans hdk.2.2.1.symm
  have hj3 : j.val = 3 ↔ k.val = 3 := hdj.2.2.2.trans hdk.2.2.2.symm
  by_cases hja : j.val < 4
  · rcases (by omega : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3) with h | h | h | h
    · exact hne (Fin.ext (h.trans (hj0.mp h).symm))
    · exact hne (Fin.ext (h.trans (hj1.mp h).symm))
    · exact hne (Fin.ext (h.trans (hj2.mp h).symm))
    · exact hne (Fin.ext (h.trans (hj3.mp h).symm))
  · have hka : 4 ≤ k.val := by omega
    have hej := hjc.2.2.2.2 (by omega)
    have hek := hkc.2.2.2.2 hka
    have hcoord := congrFun heq ⟨j.val - 1, by omega⟩
    rw [hej, hek, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, stdBasis_apply,
      stdBasis_apply] at hcoord
    simp only [↓reduceIte, mul_one] at hcoord
    split_ifs at hcoord with heqk
    · have hv := congrArg Fin.val heqk; dsimp at hv
      exact hne (Fin.ext (by omega))
    · norm_num at hcoord

private theorem piNM_dual_eval_stdBasis {n m : ℕ} (hn : 3 ≤ n) (hm : n + 1 ≤ m)
    (c : Fin n → ℚ) (t : Fin m) :
    dualVec (piNMLM n m) c t =
      if t.val = 0 then 2 * c ⟨0, by omega⟩
      else if t.val = 1 then c ⟨0, by omega⟩ + c ⟨2, by omega⟩
      else if t.val = 2 then 2 * c ⟨1, by omega⟩
      else if t.val = 3 then c ⟨1, by omega⟩ + c ⟨2, by omega⟩
      else if h : t.val ≤ n then 2 * c ⟨t.val - 1, by omega⟩
      else 0 := by
  have hdot : dualVec (piNMLM n m) c t = c ⬝ᵥ piNMLM n m (stdBasis t) := by
    rw [← dotProduct_stdBasis (dualVec (piNMLM n m) c) t, dualVec_dot]
  rw [hdot]
  by_cases ht : t.val ≤ n
  · have htc := piNM_col_eval_cases hn hm ht
    rcases (by omega : t.val = 0 ∨ t.val = 1 ∨ t.val = 2 ∨ t.val = 3 ∨ 4 ≤ t.val) with
      h | h | h | h | h
    · rw [htc.1 h, dotProduct_smul, dotProduct_stdBasis]; simp [h]
    · rw [htc.2.1 h, dotProduct_add, dotProduct_stdBasis, dotProduct_stdBasis]; simp [h]
    · rw [htc.2.2.1 h, dotProduct_smul, dotProduct_stdBasis]; simp [h]
    · rw [htc.2.2.2.1 h, dotProduct_add, dotProduct_stdBasis, dotProduct_stdBasis]; simp [h]
    · rw [htc.2.2.2.2 h, dotProduct_smul, dotProduct_stdBasis]
      simp [show t.val ≠ 0 by omega, show t.val ≠ 1 by omega, show t.val ≠ 2 by omega,
        show t.val ≠ 3 by omega, ht]
  · rw [piNMLM_stdBasis_gt_n hn hm (by omega), dotProduct_zero]
    simp [show t.val ≠ 0 by omega, show t.val ≠ 1 by omega, show t.val ≠ 2 by omega,
      show t.val ≠ 3 by omega, ht]

private theorem polyP_edge_of_dual_bound {n m : ℕ} (hn : 3 ≤ n) (hm : n + 1 ≤ m)
    {j k : Fin m} (hj : j.val ≤ n) (hk : k.val ≤ n) (hjk : j ≠ k) (c : Fin n → ℚ)
    (hcj : dualVec (piNMLM n m) c j = 1) (hck : dualVec (piNMLM n m) c k = 1)
    (hstrict : ∀ t : Fin m, t ≠ j → t ≠ k → dualVec (piNMLM n m) c t < 1) :
    IsEdgeDir (polyP n) (piNMLM n m (stdBasis j) - piNMLM n m (stdBasis k)) := by
  let u := piNMLM n m (stdBasis j)
  let v := piNMLM n m (stdBasis k)
  have huv_ne : u ≠ v := fun heq => hjk (piNM_col_inj hn hm hj hk heq)
  have huV := (polyP_col_isVertex_and_isEdgeDir hn hm j hj).1
  have hvV := (polyP_col_isVertex_and_isEdgeDir hn hm k hk).1
  have hmem : ∀ y ∈ ({u, v} : Set (Fin n → ℚ)), y ∈ polyP n := fun y hy => by
    rcases hy with rfl | rfl <;> [exact huV.1; exact hvV.1]
  have hle : ∀ x ∈ polyP n, c ⬝ᵥ x ≤ 1 := fun x hx => by
    rw [← piNM_unitSimplex_eq hn hm] at hx
    rcases hx with ⟨y, ⟨hy_nn, hy_sum⟩, rfl⟩
    rw [← dualVec_dot]
    have hpt : ∀ t : Fin m, dualVec (piNMLM n m) c t * y t ≤ y t := fun t => by
      by_cases htj : t = j
      · subst htj; rw [hcj, one_mul]
      · by_cases htk : t = k
        · subst htk; rw [hck, one_mul]
        · exact mul_le_of_le_one_left (hy_nn t) (hstrict t htj htk).le
    calc
      dualVec (piNMLM n m) c ⬝ᵥ y = ∑ t : Fin m, dualVec (piNMLM n m) c t * y t := rfl
      _ ≤ ∑ t : Fin m, y t := Finset.sum_le_sum fun t _ => hpt t
      _ ≤ 1 := hy_sum
  have hface : IsFace (polyP n) (convexHull ℚ {u, v}) := by
    refine ⟨convexHull_min hmem (polyP_convex hn), Or.inr ⟨c, 1, hle, ?_⟩⟩
    ext x; simp only [Set.mem_ofPred_eq]
    constructor
    · intro hx
      refine ⟨convexHull_min hmem (polyP_convex hn) hx, ?_⟩
      let ψ : (Fin n → ℚ) →ₗ[ℚ] ℚ :=
        { toFun := fun z => c ⬝ᵥ z
          map_add' := fun a b => dotProduct_add c a b
          map_smul' := fun r a => by simp [dotProduct_smul] }
      change x ∈ ψ ⁻¹' {1}
      refine convexHull_min (fun y hy => ?_) ((convex_singleton 1).linear_preimage ψ) hx
      rcases hy with rfl | rfl
      · change c ⬝ᵥ piNMLM n m (stdBasis j) = 1
        rw [← dualVec_dot, dotProduct_stdBasis]; exact hcj
      · change c ⬝ᵥ piNMLM n m (stdBasis k) = 1
        rw [← dualVec_dot, dotProduct_stdBasis]; exact hck
    · rintro ⟨hxP, hcx⟩
      rw [← piNM_unitSimplex_eq hn hm] at hxP
      rcases hxP with ⟨y, ⟨hy_nn, hy_sum⟩, rfl⟩
      rw [← dualVec_dot] at hcx
      have hdiff_nonneg : ∀ t : Fin m, 0 ≤ (1 - dualVec (piNMLM n m) c t) * y t := fun t => by
        refine mul_nonneg (sub_nonneg.mpr ?_) (hy_nn t)
        by_cases htj : t = j
        · subst htj; rw [hcj]
        · by_cases htk : t = k
          · subst htk; rw [hck]
          · exact (hstrict t htj htk).le
      have hdiff_sum_eq :
          ∑ t : Fin m, (1 - dualVec (piNMLM n m) c t) * y t = (∑ t : Fin m, y t) - 1 := by
        have h1 : ∀ t : Fin m, (1 - dualVec (piNMLM n m) c t) * y t =
            y t - dualVec (piNMLM n m) c t * y t := fun t => by ring
        rw [Finset.sum_congr rfl fun t _ => h1 t, Finset.sum_sub_distrib]
        change (∑ t : Fin m, y t) - dualVec (piNMLM n m) c ⬝ᵥ y = _
        linarith
      have hsum_ge1 : 1 ≤ ∑ t : Fin m, y t := by
        have h0 : 0 ≤ ∑ t : Fin m, (1 - dualVec (piNMLM n m) c t) * y t :=
          Finset.sum_nonneg fun t _ => hdiff_nonneg t
        linarith
      have hsum_eq1 : (∑ t : Fin m, y t) = 1 := le_antisymm hy_sum hsum_ge1
      have hdiff_sum0 : ∑ t : Fin m, (1 - dualVec (piNMLM n m) c t) * y t = 0 := by linarith
      have hy_zero : ∀ t : Fin m, t ≠ j → t ≠ k → y t = 0 := fun t htj htk => by
        have hterm0 : (1 - dualVec (piNMLM n m) c t) * y t = 0 := by
          have hle_sum : (1 - dualVec (piNMLM n m) c t) * y t ≤ 0 := by
            have := Finset.single_le_sum (fun r _ => hdiff_nonneg r) (Finset.mem_univ t)
            linarith
          exact le_antisymm hle_sum (hdiff_nonneg t)
        rcases mul_eq_zero.mp hterm0 with hpos | hy0
        · linarith [hstrict t htj htk]
        · exact hy0
      have hy_sum_jk : y j + y k = 1 := by
        have hsp : ∑ t : Fin m, y t = y j + y k := by
          rw [← Finset.add_sum_erase _ y (Finset.mem_univ j)]
          rw [← Finset.add_sum_erase _ y (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩)]
          have hrest : ∑ t ∈ (Finset.univ.erase j).erase k, y t = 0 :=
            Finset.sum_eq_zero fun t ht =>
              hy_zero t (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
                (Finset.mem_erase.mp ht).1
          rw [hrest, add_zero]
        linarith
      have hy_eq : y = y j • stdBasis j + (1 - y j) • stdBasis k := by
        ext t; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdBasis_apply]
        by_cases htj : t = j
        · subst htj; simp [hjk]
        · by_cases htk : t = k
          · subst htk; simp [hjk.symm]; linarith
          · simp [htj, htk, hy_zero t htj htk]
      rw [hy_eq, map_add, map_smul, map_smul]
      exact (convex_convexHull ℚ ({u, v} : Set (Fin n → ℚ)))
        (subset_convexHull ℚ _ (by simp [u])) (subset_convexHull ℚ _ (by simp [v]))
        (hy_nn j) (by linarith [hy_nn k]) (by ring)
  exact ⟨sub_ne_zero.mpr huv_ne, Or.inr ⟨u, v, ⟨huv_ne, huV, hvV, hface⟩,
    1, one_ne_zero, by simp [u, v]⟩⟩

private theorem isEdgeDir_neg_iff {n : ℕ} {P : Set (Fin n → ℚ)} {g : Fin n → ℚ} :
    IsEdgeDir P (-g) ↔ IsEdgeDir P g := by
  have h : ∀ w : Fin n → ℚ, IsEdgeDir P w → IsEdgeDir P (-w) := by
    rintro w ⟨hw, ⟨r, hr, c, hc, rfl⟩ | ⟨u, v, hadj, c, hc, rfl⟩⟩
    · exact ⟨neg_ne_zero.mpr hw, Or.inl ⟨r, hr, -c, neg_ne_zero.mpr hc, by simp⟩⟩
    · exact ⟨neg_ne_zero.mpr hw, Or.inr ⟨u, v, hadj, -c, neg_ne_zero.mpr hc, by simp⟩⟩
  exact ⟨fun h1 => by simpa using h (-g) h1, h g⟩

private theorem piNM_dual_polyPDualVec {n m : ℕ} (hn : 3 ≤ n) (hm : n + 1 ≤ m)
    (w0 w1 w2 wa wb : ℚ) (sa sb : Fin n) (hsa : 3 ≤ sa.val) (hsb : 3 ≤ sb.val)
    (t : Fin m) :
    let c : Fin n → ℚ :=
      w0 • stdBasis ⟨0, by omega⟩ + w1 • stdBasis ⟨1, by omega⟩ + w2 • stdBasis ⟨2, by omega⟩ +
        wa • stdBasis sa + wb • stdBasis sb
    dualVec (piNMLM n m) c t =
      if t.val = 0 then 2 * w0
      else if t.val = 1 then w0 + w2
      else if t.val = 2 then 2 * w1
      else if t.val = 3 then w1 + w2
      else if t.val ≤ n then
        2 * ((if t.val - 1 = sa.val then wa else 0) + (if t.val - 1 = sb.val then wb else 0))
      else 0 := by
  intro c
  have hval : ∀ i : Fin n, c i =
      (if i.val = 0 then w0 else 0) + (if i.val = 1 then w1 else 0) +
        (if i.val = 2 then w2 else 0) + (if i.val = sa.val then wa else 0) +
        (if i.val = sb.val then wb else 0) := fun i => by
    dsimp [c]
    simp only [stdBasis_apply, Fin.ext_iff, mul_ite, mul_one, mul_zero]
  rw [piNM_dual_eval_stdBasis hn hm]
  rcases (by omega : t.val = 0 ∨ t.val = 1 ∨ t.val = 2 ∨ t.val = 3 ∨
      (4 ≤ t.val ∧ t.val ≤ n) ∨ n < t.val) with ht | ht | ht | ht | ⟨ht4, htn⟩ | hgt
  · rw [ite_eq_left ht, ite_eq_left ht, hval ⟨0, by omega⟩]
    simp [show (0 : ℕ) ≠ 1 by omega, show (0 : ℕ) ≠ 2 by omega,
      show (0 : ℕ) ≠ sa.val by omega, show (0 : ℕ) ≠ sb.val by omega]
  · rw [ite_eq_right (by omega), ite_eq_left ht, ite_eq_right (by omega), ite_eq_left ht,
      hval ⟨0, by omega⟩, hval ⟨2, by omega⟩]
    simp [show (0 : ℕ) ≠ 1 by omega, show (0 : ℕ) ≠ 2 by omega, show (2 : ℕ) ≠ 0 by omega,
      show (2 : ℕ) ≠ 1 by omega, show (0 : ℕ) ≠ sa.val by omega, show (0 : ℕ) ≠ sb.val by omega,
      show (2 : ℕ) ≠ sa.val by omega, show (2 : ℕ) ≠ sb.val by omega]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ht,
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ht, hval ⟨1, by omega⟩]
    simp [show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ 2 by omega,
      show (1 : ℕ) ≠ sa.val by omega, show (1 : ℕ) ≠ sb.val by omega]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ht,
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ht,
      hval ⟨1, by omega⟩, hval ⟨2, by omega⟩]
    simp [show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ 2 by omega, show (2 : ℕ) ≠ 0 by omega,
      show (2 : ℕ) ≠ 1 by omega, show (1 : ℕ) ≠ sa.val by omega, show (1 : ℕ) ≠ sb.val by omega,
      show (2 : ℕ) ≠ sa.val by omega, show (2 : ℕ) ≠ sb.val by omega]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), dite_eq_left htn,
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left htn, hval ⟨t.val - 1, by omega⟩]
    simp [show t.val - 1 ≠ 0 by omega, show t.val - 1 ≠ 1 by omega, show t.val - 1 ≠ 2 by omega]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), dite_eq_right (Nat.not_le.mpr hgt),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (Nat.not_le.mpr hgt)]

private theorem polyP_edge_tail {n m : ℕ} (hn : 3 ≤ n) (hm : n + 1 ≤ m)
    {a b : Fin m} (ha : a.val ≤ n) (hb4 : 4 ≤ b.val) (hb : b.val ≤ n) (hab : a.val < b.val)
    (w0 w1 w2 wa : ℚ) (sa : Fin n) (hsa : 3 ≤ sa.val)
    (h0 : if a.val = 0 then 2 * w0 = 1 else 2 * w0 < 1)
    (h1 : if a.val = 1 then w0 + w2 = 1 else w0 + w2 < 1)
    (h2 : if a.val = 2 then 2 * w1 = 1 else 2 * w1 < 1)
    (h3 : if a.val = 3 then w1 + w2 = 1 else w1 + w2 < 1)
    (hwa : if 4 ≤ a.val then sa.val = a.val - 1 ∧ wa = 1 / 2 else wa = 0) :
    IsEdgeDir (polyP n) (piNMLM n m (stdBasis a) - piNMLM n m (stdBasis b)) := by
  let sb : Fin n := ⟨b.val - 1, by omega⟩
  have hsb : 3 ≤ sb.val := by dsimp [sb]; omega
  let c : Fin n → ℚ :=
    w0 • stdBasis ⟨0, by omega⟩ + w1 • stdBasis ⟨1, by omega⟩ + w2 • stdBasis ⟨2, by omega⟩ +
      wa • stdBasis sa + (1 / 2 : ℚ) • stdBasis sb
  have hne : a ≠ b := Fin.ne_of_val_ne (by omega)
  have heval := piNM_dual_polyPDualVec hn hm w0 w1 w2 wa (1 / 2) sa sb hsa hsb
  refine polyP_edge_of_dual_bound hn hm ha hb hne c ?_ ?_ (fun t hta htb => ?_)
  · rw [heval a]
    rcases (by omega : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 ∨ 4 ≤ a.val) with
      ha0 | ha1 | ha2 | ha3 | ha4
    · rw [ite_eq_left ha0]; simpa [ha0] using h0
    · rw [ite_eq_right (by omega), ite_eq_left ha1]; simpa [ha1] using h1
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ha2]; simpa [ha2] using h2
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left ha3]; simpa [ha3] using h3
    · have hwa' : sa.val = a.val - 1 ∧ wa = 1 / 2 := by simpa [ha4] using hwa
      have hsb_ne : a.val - 1 ≠ sb.val := by dsimp [sb]; omega
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_left ha, ite_eq_left hwa'.1.symm,
        ite_eq_right hsb_ne, hwa'.2]; norm_num
  · rw [heval b]
    have hsb_eq : b.val - 1 = sb.val := rfl
    have ha_branch : (if b.val - 1 = sa.val then wa else 0) = 0 := by
      by_cases ha4 : 4 ≤ a.val
      · have hwa' : sa.val = a.val - 1 ∧ wa = 1 / 2 := by simpa [ha4] using hwa
        exact ite_eq_right (by omega)
      · have hwa0 : wa = 0 := by simpa [ha4] using hwa
        simp [hwa0]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left hb, ite_eq_left hsb_eq, ha_branch]; norm_num
  · have hta_val : t.val ≠ a.val := fun h => hta (Fin.ext h)
    have htb_val : t.val ≠ b.val := fun h => htb (Fin.ext h)
    rw [heval t]
    rcases (by omega : t.val = 0 ∨ t.val = 1 ∨ t.val = 2 ∨ t.val = 3 ∨
        (4 ≤ t.val ∧ t.val ≤ n) ∨ n < t.val) with ht | ht | ht | ht | ⟨ht4, htn⟩ | hgt
    · rw [ite_eq_left ht]; simpa [show a.val ≠ 0 by omega] using h0
    · rw [ite_eq_right (by omega), ite_eq_left ht]; simpa [show a.val ≠ 1 by omega] using h1
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ht]
      simpa [show a.val ≠ 2 by omega] using h2
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left ht]; simpa [show a.val ≠ 3 by omega] using h3
    · have hsb_ne : t.val - 1 ≠ sb.val := by dsimp [sb]; omega
      have ha_branch : (if t.val - 1 = sa.val then wa else 0) = 0 := by
        by_cases ha4 : 4 ≤ a.val
        · have hwa' : sa.val = a.val - 1 ∧ wa = 1 / 2 := by simpa [ha4] using hwa
          exact ite_eq_right (by omega)
        · have hwa0 : wa = 0 := by simpa [ha4] using hwa
          simp [hwa0]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_left htn, ha_branch, ite_eq_right hsb_ne]; norm_num
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (Nat.not_le.mpr hgt)]; norm_num

private theorem polyP_edge_base {n m : ℕ} (hn : 3 ≤ n) (hm : n + 1 ≤ m)
    {a b : Fin m} (ha : a.val ≤ 3) (hb : b.val ≤ 3) (hab : a ≠ b) (w0 w1 w2 : ℚ)
    (h0 : if a.val = 0 ∨ b.val = 0 then 2 * w0 = 1 else 2 * w0 < 1)
    (h1 : if a.val = 1 ∨ b.val = 1 then w0 + w2 = 1 else w0 + w2 < 1)
    (h2 : if a.val = 2 ∨ b.val = 2 then 2 * w1 = 1 else 2 * w1 < 1)
    (h3 : if a.val = 3 ∨ b.val = 3 then w1 + w2 = 1 else w1 + w2 < 1) :
    IsEdgeDir (polyP n) (piNMLM n m (stdBasis a) - piNMLM n m (stdBasis b)) := by
  let c : Fin n → ℚ :=
    w0 • stdBasis ⟨0, by omega⟩ + w1 • stdBasis ⟨1, by omega⟩ + w2 • stdBasis ⟨2, by omega⟩
  have heval : ∀ t : Fin m, dualVec (piNMLM n m) c t =
      if t.val = 0 then 2 * w0
      else if t.val = 1 then w0 + w2
      else if t.val = 2 then 2 * w1
      else if t.val = 3 then w1 + w2
      else 0 := fun t => by
    have hc_eq : c = w0 • stdBasis ⟨0, by omega⟩ + w1 • stdBasis ⟨1, by omega⟩ +
        w2 • stdBasis ⟨2, by omega⟩ := rfl
    have hc0 : c ⟨0, by omega⟩ = w0 := by
      rw [hc_eq]; simp [stdBasis_apply, Fin.ext_iff]
    have hc1 : c ⟨1, by omega⟩ = w1 := by
      rw [hc_eq]; simp [stdBasis_apply, Fin.ext_iff]
    have hc2 : c ⟨2, by omega⟩ = w2 := by
      rw [hc_eq]; simp [stdBasis_apply, Fin.ext_iff]
    have hct : ∀ i : Fin n, 3 ≤ i.val → c i = 0 := fun i hi => by
      rw [hc_eq]; simp [stdBasis_apply, Fin.ext_iff, show i.val ≠ 0 by omega,
        show i.val ≠ 1 by omega, show i.val ≠ 2 by omega]
    rw [piNM_dual_eval_stdBasis hn hm]
    rcases (by omega : t.val = 0 ∨ t.val = 1 ∨ t.val = 2 ∨ t.val = 3 ∨
        (4 ≤ t.val ∧ t.val ≤ n) ∨ n < t.val) with ht | ht | ht | ht | ⟨ht4, htn⟩ | hgt
    · rw [ite_eq_left ht, ite_eq_left ht, hc0]
    · rw [ite_eq_right (by omega), ite_eq_left ht, ite_eq_right (by omega), ite_eq_left ht,
        hc0, hc2]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ht,
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ht, hc1]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ht,
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ht,
        hc1, hc2]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), dite_eq_left htn,
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), hct ⟨t.val - 1, by omega⟩ (by simp; omega), mul_zero]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), dite_eq_right (Nat.not_le.mpr hgt),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
  refine polyP_edge_of_dual_bound hn hm (by omega) (by omega) hab c ?_ ?_ (fun t hta htb => ?_)
  · rw [heval a]
    rcases (by omega : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3) with
      ha0 | ha1 | ha2 | ha3
    · rw [ite_eq_left ha0]; simpa [ha0] using h0
    · rw [ite_eq_right (by omega), ite_eq_left ha1]; simpa [ha1] using h1
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ha2]; simpa [ha2] using h2
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left ha3]; simpa [ha3] using h3
  · rw [heval b]
    rcases (by omega : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 ∨ b.val = 3) with
      hb0 | hb1 | hb2 | hb3
    · rw [ite_eq_left hb0]; simpa [hb0] using h0
    · rw [ite_eq_right (by omega), ite_eq_left hb1]; simpa [hb1] using h1
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hb2]; simpa [hb2] using h2
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left hb3]; simpa [hb3] using h3
  · have hta_val : t.val ≠ a.val := fun h => hta (Fin.ext h)
    have htb_val : t.val ≠ b.val := fun h => htb (Fin.ext h)
    rw [heval t]
    rcases (by omega : t.val = 0 ∨ t.val = 1 ∨ t.val = 2 ∨ t.val = 3 ∨ 4 ≤ t.val) with
      ht | ht | ht | ht | ht
    · rw [ite_eq_left ht]; simpa [show a.val ≠ 0 by omega, show b.val ≠ 0 by omega] using h0
    · rw [ite_eq_right (by omega), ite_eq_left ht]
      simpa [show a.val ≠ 1 by omega, show b.val ≠ 1 by omega] using h1
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ht]
      simpa [show a.val ≠ 2 by omega, show b.val ≠ 2 by omega] using h2
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left ht]; simpa [show a.val ≠ 3 by omega, show b.val ≠ 3 by omega] using h3
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]; norm_num

/-- Every difference `piNMLM n m (stdBasis j - stdBasis k)` (`j, k ≤ n`, `j ≠ k`,
`{j, k} ∉ {{0, 3}, {1, 2}}`) is an edge direction of `polyP n` (`3 ≤ n`, `n + 1 ≤ m`). -/
theorem polyP_col_diff_isEdgeDir {n m : ℕ} (hn : 3 ≤ n) (hm : n + 1 ≤ m)
    {j k : Fin m} (hj : j.val ≤ n) (hk : k.val ≤ n) (hjk : j ≠ k)
    (h03 : ¬ (j.val = 0 ∧ k.val = 3)) (h30 : ¬ (j.val = 3 ∧ k.val = 0))
    (h12 : ¬ (j.val = 1 ∧ k.val = 2)) (h21 : ¬ (j.val = 2 ∧ k.val = 1)) :
    IsEdgeDir (polyP n) (piNMLM n m (stdBasis j - stdBasis k)) := by
  rw [map_sub]
  have aux : ∀ (a b : Fin m), a.val ≤ n → b.val ≤ n → a.val < b.val →
      ¬ (a.val = 0 ∧ b.val = 3) → ¬ (a.val = 1 ∧ b.val = 2) →
      IsEdgeDir (polyP n) (piNMLM n m (stdBasis a) - piNMLM n m (stdBasis b)) := by
    intro a b ha hb hab h03' h12'
    have hne : a ≠ b := Fin.ne_of_val_ne (by omega)
    by_cases ha0 : a.val = 0
    · by_cases hb1 : b.val = 1
      · refine polyP_edge_base hn hm (by omega) (by omega) hne (1 / 2) 0 (1 / 2) ?_ ?_ ?_ ?_
        · simp [ha0]
        · simp [hb1]; norm_num
        · simp [ha0, hb1]
        · simp [ha0, hb1]; norm_num
      · by_cases hb2 : b.val = 2
        · refine polyP_edge_base hn hm (by omega) (by omega) hne (1 / 2) (1 / 2) 0 ?_ ?_ ?_ ?_
          · simp [ha0]
          · simp [ha0, hb2]; norm_num
          · simp [hb2]
          · simp [ha0, hb2]; norm_num
        · have hb4 : 4 ≤ b.val := by omega
          refine polyP_edge_tail hn hm ha hb4 hb hab (1 / 2) 0 0 0 ⟨3, by omega⟩ (by simp)
            (by simp [ha0]) (by simp [ha0]; norm_num)
            (by simp [ha0]) (by simp [ha0]) (by simp [ha0])
    · by_cases ha1 : a.val = 1
      · by_cases hb3 : b.val = 3
        · refine polyP_edge_base hn hm (by omega) (by omega) hne 0 0 1 ?_ ?_ ?_ ?_
          · simp [ha1, hb3]
          · simp [ha1]
          · simp [ha1, hb3]
          · simp [hb3]
        · have hb4 : 4 ≤ b.val := by omega
          refine polyP_edge_tail hn hm ha hb4 hb hab (1 / 4) (-1 / 2) (3 / 4) 0
            ⟨3, by omega⟩ (by simp)
            (by simp [ha1]; norm_num) (by simp [ha1]; norm_num)
            (by simp [ha1]; norm_num) (by simp [ha1]; norm_num) (by simp [ha1])
      · by_cases ha2 : a.val = 2
        · by_cases hb3 : b.val = 3
          · refine polyP_edge_base hn hm (by omega) (by omega) hne 0 (1 / 2) (1 / 2) ?_ ?_ ?_ ?_
            · simp [ha2, hb3]
            · simp [ha2, hb3]; norm_num
            · simp [ha2]
            · simp [hb3]; norm_num
          · have hb4 : 4 ≤ b.val := by omega
            refine polyP_edge_tail hn hm ha hb4 hb hab 0 (1 / 2) 0 0 ⟨3, by omega⟩ (by simp)
              (by simp [ha2]) (by simp [ha2])
              (by simp [ha2]) (by simp [ha2]; norm_num) (by simp [ha2])
        · by_cases ha3 : a.val = 3
          · have hb4 : 4 ≤ b.val := by omega
            refine polyP_edge_tail hn hm ha hb4 hb hab (-1 / 2) (1 / 4) (3 / 4) 0
              ⟨3, by omega⟩ (by simp)
              (by simp [ha3]; norm_num) (by simp [ha3]; norm_num)
              (by simp [ha3]; norm_num) (by simp [ha3]; norm_num) (by simp [ha3])
          · have ha4 : 4 ≤ a.val := by omega
            have hb4 : 4 ≤ b.val := by omega
            refine polyP_edge_tail hn hm ha hb4 hb hab 0 0 0 (1 / 2)
              ⟨a.val - 1, by omega⟩ (by simp; omega)
              (by simp [show a.val ≠ 0 by omega])
              (by simp [show a.val ≠ 1 by omega])
              (by simp [show a.val ≠ 2 by omega])
              (by simp [show a.val ≠ 3 by omega])
              (by simp [ha4])
  rcases Nat.lt_trichotomy j.val k.val with hjk_lt | hjk_eq | hkj_lt
  · exact aux j k hj hk hjk_lt h03 h12
  · exact absurd (Fin.ext hjk_eq) hjk
  · rw [show piNMLM n m (stdBasis j) - piNMLM n m (stdBasis k) =
        -(piNMLM n m (stdBasis k) - piNMLM n m (stdBasis j)) by ring]
    exact isEdgeDir_neg_iff.mpr (aux k j hk hj hkj_lt (fun h => h30 ⟨h.2, h.1⟩)
      (fun h => h21 ⟨h.2, h.1⟩))

/-- The vertices of `polyP n` are precisely `0` and `piNMLM n m (stdBasis j)` for `j ≤ n`. -/
theorem polyP_isVertex_iff {n m : ℕ} (hn : 3 ≤ n) (hm : n + 1 ≤ m) (v : Fin n → ℚ) :
    IsVertex (polyP n) v ↔
      v = 0 ∨ ∃ j : Fin m, j.val ≤ n ∧ v = piNMLM n m (stdBasis j) := by
  constructor
  · intro hv
    have hvP := hv.1
    rw [← piNM_unitSimplex_eq hn hm] at hvP
    rcases hvP with ⟨y, ⟨hy_nn, hy_sum⟩, hy_eq⟩
    let y' : Fin m → ℚ := fun j => if j.val ≤ n then y j else 0
    have hy'_nn : ∀ j : Fin m, 0 ≤ y' j := fun j => by
      dsimp [y']; split_ifs <;> [exact hy_nn j; exact le_rfl]
    have hy'_sum : (∑ j : Fin m, y' j) ≤ 1 := le_trans (Finset.sum_le_sum fun j _ => by
      dsimp [y']; split_ifs <;> [exact le_rfl; exact hy_nn j]) hy_sum
    have hy'_eq : piNMLM n m y' = v := by
      rw [← hy_eq]
      have hdiff : y - y' = ∑ j ∈ Finset.univ.filter (fun j : Fin m => n < j.val),
          y j • stdBasis j := by
        ext i; rw [Finset.sum_apply]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          stdBasis_apply, y']
        by_cases hin : i.val ≤ n
        · rw [ite_eq_left hin, sub_self, Finset.sum_eq_zero]
          intro j hj; simp [show i ≠ j from Fin.ne_of_val_ne (by
            have := (Finset.mem_filter.mp hj).2; omega)]
        · rw [ite_eq_right hin, sub_zero, Finset.sum_eq_single i]
          · simp
          · intro j _ hij; simp [hij.symm]
          · intro hi; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩) hi
      have hmap0 : piNMLM n m (y - y') = 0 := by
        rw [hdiff, map_sum, Finset.sum_eq_zero]
        intro j hj; rw [map_smul, piNMLM_stdBasis_gt_n hn hm (Finset.mem_filter.mp hj).2, smul_zero]
      rw [map_sub, sub_eq_zero] at hmap0
      exact hmap0.symm
    have huniq_nz : ∀ j k : Fin m, j ≠ k → 0 < y' j → 0 < y' k → False := fun j k hjk hj_pos hk_pos => by
      let eps := min (y' j) (y' k)
      have heps : 0 < eps := lt_min hj_pos hk_pos
      have hzero_d : (∑ t : Fin m, (eps • (stdBasis j - stdBasis k)) t) = 0 := by
        have hcon : ∀ t : Fin m, (eps • (stdBasis j - stdBasis k)) t =
            (if t = j then eps else 0) - (if t = k then eps else 0) := fun t => by
          simp [Pi.smul_apply, Pi.sub_apply, stdBasis_apply]; split_ifs <;> ring
        rw [Finset.sum_congr rfl fun t _ => hcon t, Finset.sum_sub_distrib]
        simp [Finset.sum_ite_eq']
      have hyp : y' + eps • (stdBasis j - stdBasis k) ∈ unitSimplex m := by
        refine ⟨fun t => ?_, ?_⟩
        · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, stdBasis_apply]
          by_cases htj : t = j
          · subst htj; rw [ite_eq_left rfl, ite_eq_right hjk]; linarith [hy'_nn t, heps]
          · by_cases htk : t = k
            · subst htk; have := min_le_right (y' j) (y' t)
              rw [ite_eq_right hjk.symm, ite_eq_left rfl]; linarith
            · rw [ite_eq_right htj, ite_eq_right htk]; simp [hy'_nn t]
        · rw [Finset.sum_congr rfl fun t _ => Pi.add_apply _ _ t, Finset.sum_add_distrib,
            hzero_d, add_zero]
          exact hy'_sum
      have hym : y' - eps • (stdBasis j - stdBasis k) ∈ unitSimplex m := by
        refine ⟨fun t => ?_, ?_⟩
        · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, stdBasis_apply]
          by_cases htj : t = j
          · subst htj; have := min_le_left (y' t) (y' k)
            rw [ite_eq_left rfl, ite_eq_right hjk]; linarith
          · by_cases htk : t = k
            · subst htk; rw [ite_eq_right hjk.symm, ite_eq_left rfl]; linarith [hy'_nn t, heps]
            · rw [ite_eq_right htj, ite_eq_right htk]; simp [hy'_nn t]
        · rw [Finset.sum_congr rfl fun t _ => Pi.sub_apply _ _ t, Finset.sum_sub_distrib,
            hzero_d, sub_zero]
          exact hy'_sum
      let d := eps • (piNMLM n m (stdBasis j) - piNMLM n m (stdBasis k))
      have hp : v + d ∈ polyP n := by
        rw [← piNM_unitSimplex_eq hn hm]
        exact ⟨y' + eps • (stdBasis j - stdBasis k), hyp, by
          rw [map_add, map_smul, map_sub, hy'_eq]⟩
      have hm_in : v - d ∈ polyP n := by
        rw [← piNM_unitSimplex_eq hn hm]
        exact ⟨y' - eps • (stdBasis j - stdBasis k), hym, by
          rw [map_sub, map_smul, map_sub, hy'_eq]⟩
      have hd0 := vertex_no_midpoint_step hv hp hm_in
      have hdiff0 := (smul_eq_zero.mp hd0).resolve_left heps.ne'
      have hjle : j.val ≤ n := by
        by_contra hgt; dsimp [y'] at hj_pos; simp [hgt] at hj_pos
      have hkle : k.val ≤ n := by
        by_contra hgt; dsimp [y'] at hk_pos; simp [hgt] at hk_pos
      exact hjk (piNM_col_inj hn hm hjle hkle (sub_eq_zero.mp hdiff0))
    by_cases hall0 : ∀ j : Fin m, y' j = 0
    · left; rw [← hy'_eq, show y' = 0 from funext hall0, map_zero]
    · push Not at hall0
      rcases hall0 with ⟨j, hj0⟩
      have hj_pos : 0 < y' j := lt_of_le_of_ne (hy'_nn j) (Ne.symm hj0)
      have hjle : j.val ≤ n := by
        by_contra hgt; dsimp [y'] at hj_pos; simp [hgt] at hj_pos
      have hothers : ∀ k : Fin m, k ≠ j → y' k = 0 := fun k hkj => by
        by_contra hk0
        exact huniq_nz j k hkj.symm hj_pos (lt_of_le_of_ne (hy'_nn k) (Ne.symm hk0))
      have hsum_y' : (∑ k : Fin m, y' k) = y' j := by
        rw [← Finset.add_sum_erase _ y' (Finset.mem_univ j)]
        rw [Finset.sum_eq_zero fun k hk => hothers k (Finset.mem_erase.mp hk).1, add_zero]
      have hy'j_eq1 : y' j = 1 := by
        by_contra hne1
        have hlt1 : y' j < 1 := lt_of_le_of_ne (by linarith [hsum_y', hy'_sum]) hne1
        let eps := min (y' j) (1 - y' j)
        have heps : 0 < eps := lt_min hj_pos (sub_pos.mpr hlt1)
        have hyp : y' + eps • stdBasis j ∈ unitSimplex m := ⟨fun t => by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdBasis_apply]
          split_ifs <;> linarith [hy'_nn t, heps], by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdBasis_apply, Finset.sum_add_distrib]
          have : (∑ t : Fin m, eps * (if t = j then (1 : ℚ) else 0)) = eps := by simp
          have := min_le_right (y' j) (1 - y' j)
          linarith [hsum_y']⟩
        have hym : y' - eps • stdBasis j ∈ unitSimplex m := ⟨fun t => by
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, stdBasis_apply]
          split_ifs with htj
          · subst htj; linarith [min_le_left (y' t) (1 - y' t)]
          · simp [hy'_nn t], by
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, stdBasis_apply, Finset.sum_sub_distrib]
          have : (∑ t : Fin m, eps * (if t = j then (1 : ℚ) else 0)) = eps := by simp
          linarith [hsum_y', hy'_sum, heps]⟩
        have hd0 := vertex_no_midpoint_step hv (by
          rw [← piNM_unitSimplex_eq hn hm]
          exact ⟨y' + eps • stdBasis j, hyp, by rw [map_add, map_smul, hy'_eq]⟩) (by
          rw [← piNM_unitSimplex_eq hn hm]
          exact ⟨y' - eps • stdBasis j, hym, by rw [map_sub, map_smul, hy'_eq]⟩)
        exact piNM_col_ne_zero hn hm hjle ((smul_eq_zero.mp hd0).resolve_left heps.ne')
      right
      refine ⟨j, hjle, ?_⟩
      have hy'_std : y' = stdBasis j := by
        ext t; rw [stdBasis_apply]; split_ifs with htj
        · subst htj; exact hy'j_eq1
        · exact hothers t htj
      rw [← hy'_eq, hy'_std]
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact polyP_zero_isVertex hn
    · exact (polyP_col_isVertex_and_isEdgeDir hn hm j hj).1

end HypercubeAndEdgeDirs

section FixedShapePartitionPolytopes

/-! ### Section 2: Transportation & Fixed-Shape Partition Polytopes (`Lemma 9`) -/

/-- The `k = 2`, `κ = (1, n - 1)` transportation polytope `T(n, 2, (1, n - 1)) ⊆ ℚ^{n + n}`,
represented as `(y₁, y₂)` via `splitLeft` and `splitRight`. -/
def transportPoly (n : ℕ) : Set (Fin (n + n) → ℚ) :=
  {z | (∀ i : Fin (n + n), 0 ≤ z i) ∧
    (∑ j : Fin n, splitLeft z j) = 1 ∧
    (∑ j : Fin n, splitRight z j) = (n : ℚ) - 1 ∧
    (∀ j : Fin n, splitLeft z j + splitRight z j = 1)}

/-- Linear system describing `transportPoly n`. -/
def transportSys (n : ℕ) : LinSys (2 + n) (n + n) (n + n) where
  A := Matrix.of fun r c =>
    if r.val = 0 then (if c.val < n then 1 else 0)
    else if r.val = 1 then (if n ≤ c.val then 1 else 0)
    else
      let j := r.val - 2
      if c.val = j ∨ c.val = n + j then 1 else 0
  b := fun r =>
    if r.val = 0 then 1
    else if r.val = 1 then (n : ℚ) - 1
    else 1
  B := -1
  d := 0

private theorem transportSys_row_zero (n : ℕ) (hn : 1 ≤ n) (z : Fin (n + n) → ℚ) :
    ((transportSys n).A *ᵥ z) ⟨0, by omega⟩ = ∑ j : Fin n, splitLeft z j ∧
      (transportSys n).b ⟨0, by omega⟩ = 1 := by
  refine ⟨?_, by simp [transportSys]⟩
  change (∑ c : Fin (n + n), (transportSys n).A ⟨0, by omega⟩ c * z c) = _
  rw [Fin.sum_univ_add]
  have s1 : (∑ i : Fin n, (transportSys n).A ⟨0, by omega⟩ (Fin.castAdd n i) *
      z (Fin.castAdd n i)) = ∑ i : Fin n, splitLeft z i :=
    Finset.sum_congr rfl fun i _ => by
      dsimp only [transportSys, Matrix.of_apply, Fin.val_castAdd]
      rw [ite_eq_left (rfl : (0 : ℕ) = 0), ite_eq_left i.isLt, one_mul]; rfl
  have s2 : (∑ i : Fin n, (transportSys n).A ⟨0, by omega⟩ (Fin.natAdd n i) *
      z (Fin.natAdd n i)) = 0 :=
    Finset.sum_eq_zero fun i _ => by
      dsimp only [transportSys, Matrix.of_apply, Fin.val_natAdd]
      rw [ite_eq_left (rfl : (0 : ℕ) = 0), ite_eq_right (by omega), zero_mul]
  rw [s1, s2, add_zero]

private theorem transportSys_row_one (n : ℕ) (hn : 1 ≤ n) (z : Fin (n + n) → ℚ) :
    ((transportSys n).A *ᵥ z) ⟨1, by omega⟩ = ∑ j : Fin n, splitRight z j ∧
      (transportSys n).b ⟨1, by omega⟩ = (n : ℚ) - 1 := by
  refine ⟨?_, by simp [transportSys]⟩
  change (∑ c : Fin (n + n), (transportSys n).A ⟨1, by omega⟩ c * z c) = _
  rw [Fin.sum_univ_add]
  have s1 : (∑ i : Fin n, (transportSys n).A ⟨1, by omega⟩ (Fin.castAdd n i) *
      z (Fin.castAdd n i)) = 0 :=
    Finset.sum_eq_zero fun i _ => by
      dsimp only [transportSys, Matrix.of_apply, Fin.val_castAdd]
      rw [ite_eq_right (by omega), ite_eq_left (rfl : (1 : ℕ) = 1),
        ite_eq_right (by omega : ¬ n ≤ i.val), zero_mul]
  have s2 : (∑ i : Fin n, (transportSys n).A ⟨1, by omega⟩ (Fin.natAdd n i) *
      z (Fin.natAdd n i)) = ∑ i : Fin n, splitRight z i :=
    Finset.sum_congr rfl fun i _ => by
      dsimp only [transportSys, Matrix.of_apply, Fin.val_natAdd]
      rw [ite_eq_right (by omega), ite_eq_left (rfl : (1 : ℕ) = 1),
        ite_eq_left (by omega : n ≤ n + i.val), one_mul]; rfl
  rw [s1, s2, zero_add]

private theorem transportSys_row_pair (n : ℕ) (j : Fin n) (z : Fin (n + n) → ℚ) :
    ((transportSys n).A *ᵥ z) ⟨2 + j.val, by omega⟩ = splitLeft z j + splitRight z j ∧
      (transportSys n).b ⟨2 + j.val, by omega⟩ = 1 := by
  refine ⟨?_, by
    dsimp only [transportSys]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]⟩
  change (∑ c : Fin (n + n), (transportSys n).A ⟨2 + j.val, by omega⟩ c * z c) = _
  rw [Fin.sum_univ_add]
  have s1 : (∑ i : Fin n, (transportSys n).A ⟨2 + j.val, by omega⟩ (Fin.castAdd n i) *
      z (Fin.castAdd n i)) = splitLeft z j := by
    rw [Finset.sum_eq_single j]
    · dsimp only [transportSys, Matrix.of_apply, Fin.val_castAdd]
      rw [ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left (Or.inl (by simp)), one_mul]; rfl
    · intro i _ hij
      have hine : i.val ≠ j.val := fun h => hij (Fin.ext h)
      dsimp only [transportSys, Matrix.of_apply, Fin.val_castAdd]
      rw [ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by simp; omega), zero_mul]
    · intro h; exact absurd (Finset.mem_univ j) h
  have s2 : (∑ i : Fin n, (transportSys n).A ⟨2 + j.val, by omega⟩ (Fin.natAdd n i) *
      z (Fin.natAdd n i)) = splitRight z j := by
    rw [Finset.sum_eq_single j]
    · dsimp only [transportSys, Matrix.of_apply, Fin.val_natAdd]
      rw [ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left (Or.inr (by simp)), one_mul]; rfl
    · intro i _ hij
      have hine : i.val ≠ j.val := fun h => hij (Fin.ext h)
      dsimp only [transportSys, Matrix.of_apply, Fin.val_natAdd]
      rw [ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by simp; omega), zero_mul]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [s1, s2]

/-- `(transportSys n).poly = transportPoly n` (`n ≥ 1`). -/
theorem transportSys_poly {n : ℕ} (hn : 1 ≤ n) : (transportSys n).poly = transportPoly n := by
  ext z
  simp only [LinSys.poly, transportPoly, Set.mem_ofPred_eq]
  have hB : (∀ i : Fin (n + n), ((transportSys n).B *ᵥ z) i ≤ (transportSys n).d i) ↔
      (∀ i : Fin (n + n), 0 ≤ z i) := by
    simp only [transportSys, Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply, Pi.zero_apply,
      neg_nonpos]
  rw [hB]
  constructor
  · rintro ⟨hA, hnn⟩
    refine ⟨hnn, ?_, ?_, fun j => ?_⟩
    · have h0 := congrFun hA ⟨0, by omega⟩
      rw [(transportSys_row_zero n hn z).1, (transportSys_row_zero n hn z).2] at h0; exact h0
    · have h1 := congrFun hA ⟨1, by omega⟩
      rw [(transportSys_row_one n hn z).1, (transportSys_row_one n hn z).2] at h1; exact h1
    · have hj := congrFun hA ⟨2 + j.val, by omega⟩
      rw [(transportSys_row_pair n j z).1, (transportSys_row_pair n j z).2] at hj; exact hj
  · rintro ⟨hnn, hsl, hsr, hpair⟩
    refine ⟨funext fun r => ?_, hnn⟩
    by_cases hr0 : r.val = 0
    · have hreq : r = ⟨0, by omega⟩ := Fin.ext hr0
      rw [hreq, (transportSys_row_zero n hn z).1, (transportSys_row_zero n hn z).2, hsl]
    · by_cases hr1 : r.val = 1
      · have hreq : r = ⟨1, by omega⟩ := Fin.ext hr1
        rw [hreq, (transportSys_row_one n hn z).1, (transportSys_row_one n hn z).2, hsr]
      · let j : Fin n := ⟨r.val - 2, by omega⟩
        have hreq : r = ⟨2 + j.val, by omega⟩ := Fin.ext (by simp [j]; omega)
        rw [hreq, (transportSys_row_pair n j z).1, (transportSys_row_pair n j z).2, hpair j]

private def transportSimplexVec (n : ℕ) (_hn : 5 ≤ n) (u : Fin (n - 1) → ℚ) : Fin n → ℚ :=
  fun j => if hj : j.val < n - 1 then u ⟨j.val, hj⟩ else -(∑ i : Fin (n - 1), u i)

private def transportSimplexLM (n : ℕ) (hn : 5 ≤ n) :
    (Fin (n - 1) → ℚ) →ₗ[ℚ] (Fin (n + n) → ℚ) where
  toFun u := joinVec (transportSimplexVec n hn u) (-transportSimplexVec n hn u)
  map_add' u v := by
    ext k
    induction k using Fin.addCases with
    | left j =>
      simp only [joinVec, Fin.addCases_left, Pi.add_apply, transportSimplexVec]
      by_cases hj : j.val < n - 1
      · rw [dite_eq_left hj, dite_eq_left hj, dite_eq_left hj]
      · rw [dite_eq_right hj, dite_eq_right hj, dite_eq_right hj, Finset.sum_add_distrib]; ring
    | right j =>
      simp only [joinVec, Fin.addCases_right, Pi.add_apply, Pi.neg_apply, transportSimplexVec]
      by_cases hj : j.val < n - 1
      · rw [dite_eq_left hj, dite_eq_left hj, dite_eq_left hj]; change -(u _ + v _) = _; ring
      · rw [dite_eq_right hj, dite_eq_right hj, dite_eq_right hj, Finset.sum_add_distrib]; ring
  map_smul' c u := by
    ext k
    induction k using Fin.addCases with
    | left j =>
      simp only [joinVec, Fin.addCases_left, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
        transportSimplexVec]
      by_cases hj : j.val < n - 1
      · rw [dite_eq_left hj, dite_eq_left hj]
      · rw [dite_eq_right hj, dite_eq_right hj, ← Finset.mul_sum]; ring
    | right j =>
      simp only [joinVec, Fin.addCases_right, Pi.smul_apply, Pi.neg_apply, smul_eq_mul,
        RingHom.id_apply, transportSimplexVec]
      by_cases hj : j.val < n - 1
      · rw [dite_eq_left hj, dite_eq_left hj]; ring
      · rw [dite_eq_right hj, dite_eq_right hj, ← Finset.mul_sum]; ring

private def transportSimplexOffset (n : ℕ) (hn : 5 ≤ n) : Fin (n + n) → ℚ :=
  let e : Fin n → ℚ := stdBasis ⟨n - 1, by omega⟩
  joinVec e (fun j => 1 - e j)

private theorem transportSimplex_affIso {n : ℕ} (hn : 5 ≤ n) :
    (fun u => transportSimplexLM n hn u + transportSimplexOffset n hn) '' unitSimplex (n - 1) =
      transportPoly n ∧
    Set.InjOn (fun u => transportSimplexLM n hn u + transportSimplexOffset n hn)
      (unitSimplex (n - 1)) := by
  have hsum_left : ∀ u : Fin (n - 1) → ℚ,
      (∑ j : Fin n, splitLeft (transportSimplexLM n hn u + transportSimplexOffset n hn) j) = 1 := by
    intro u
    have hsplit : (∑ j : Fin n,
        splitLeft (transportSimplexLM n hn u + transportSimplexOffset n hn) j) =
        ∑ i : Fin (n - 1 + 1),
          (if hi : i.val < n - 1 then u ⟨i.val, hi⟩ else 1 - ∑ x : Fin (n - 1), u x) := by
      refine Finset.sum_bij (fun j _ => ⟨j.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
        (fun a b _ _ h => Fin.ext (by have := congrArg Fin.val h; simp at this; exact this))
        (fun i _ => ⟨⟨i.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun j _ => ?_)
      simp only [splitLeft_add, transportSimplexLM, LinearMap.coe_mk, AddHom.coe_mk,
        splitLeft_joinVec, transportSimplexOffset, Pi.add_apply, transportSimplexVec, stdBasis_apply]
      by_cases hj : j.val < n - 1
      · have hjne : j ≠ ⟨n - 1, by omega⟩ := fin_ne_mk (by omega)
        rw [dite_eq_left hj, ite_eq_right hjne, add_zero, dite_eq_left hj]
      · have hjeq : j = ⟨n - 1, by omega⟩ := Fin.ext (by simp; omega)
        rw [dite_eq_right hj, ite_eq_left hjeq, dite_eq_right hj]; ring
    rw [hsplit, Fin.sum_univ_castSucc]
    have hfirst : (∑ i : Fin (n - 1), if hi : i.castSucc.val < n - 1 then u ⟨i.castSucc.val, hi⟩
        else 1 - ∑ x : Fin (n - 1), u x) = ∑ i : Fin (n - 1), u i :=
      Finset.sum_congr rfl fun i _ => by
        have hi : i.castSucc.val < n - 1 := by simp [i.isLt]
        rw [dite_eq_left hi]; exact congrArg u (Fin.ext (by simp))
    rw [hfirst]
    have hlast : ¬ (Fin.last (n - 1)).val < n - 1 := by simp
    rw [dite_eq_right hlast]; ring
  have hpair : ∀ (u : Fin (n - 1) → ℚ) (j : Fin n),
      splitLeft (transportSimplexLM n hn u + transportSimplexOffset n hn) j +
        splitRight (transportSimplexLM n hn u + transportSimplexOffset n hn) j = 1 := by
    intro u j
    simp only [splitLeft_add, splitRight_add, transportSimplexLM, LinearMap.coe_mk, AddHom.coe_mk,
      splitLeft_joinVec, splitRight_joinVec, transportSimplexOffset, Pi.add_apply, Pi.neg_apply]
    ring
  refine ⟨?_, fun u1 _ u2 _ h => ?_⟩
  · ext z
    simp only [Set.mem_image, transportPoly, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, ⟨hu_nn, hu_sum⟩, rfl⟩
      have hleft_nn : ∀ j : Fin n,
          0 ≤ splitLeft (transportSimplexLM n hn u + transportSimplexOffset n hn) j := by
        intro j
        simp only [splitLeft_add, transportSimplexLM, LinearMap.coe_mk, AddHom.coe_mk,
          splitLeft_joinVec, transportSimplexOffset, Pi.add_apply, transportSimplexVec,
          stdBasis_apply]
        by_cases hj : j.val < n - 1
        · rw [dite_eq_left hj, ite_eq_right (fin_ne_mk (by omega : j.val ≠ n - 1)), add_zero]
          exact hu_nn ⟨j.val, hj⟩
        · have hjeq : j = ⟨n - 1, by omega⟩ := Fin.ext (by simp; omega)
          rw [dite_eq_right hj, ite_eq_left hjeq]; linarith
      have hleft_le1 : ∀ j : Fin n,
          splitLeft (transportSimplexLM n hn u + transportSimplexOffset n hn) j ≤ 1 := fun j => by
        have := Finset.single_le_sum (fun i _ => hleft_nn i) (Finset.mem_univ j)
        linarith [hsum_left u]
      refine ⟨fun k => ?_, hsum_left u, ?_, hpair u⟩
      · induction k using Fin.addCases with
        | left j => exact hleft_nn j
        | right j => change 0 ≤ splitRight _ j; linarith [hpair u j, hleft_le1 j]
      · calc (∑ j : Fin n, splitRight (transportSimplexLM n hn u + transportSimplexOffset n hn) j)
            = ∑ j : Fin n, (1 - splitLeft (transportSimplexLM n hn u +
                transportSimplexOffset n hn) j) :=
              Finset.sum_congr rfl fun j _ => by linarith [hpair u j]
          _ = (n : ℚ) - 1 := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
                hsum_left u]
    · rintro ⟨hz_nn, hz_sl, _, hz_pair⟩
      let u : Fin (n - 1) → ℚ := fun i => splitLeft z ⟨i.val, by omega⟩
      have hu_mem : u ∈ unitSimplex (n - 1) := by
        refine ⟨fun i => hz_nn _, ?_⟩
        have hsum_split : (∑ j : Fin n, splitLeft z j) =
            (∑ i : Fin (n - 1), u i) + splitLeft z ⟨n - 1, by omega⟩ := by
          have := Fin.sum_univ_castSucc (fun i : Fin (n - 1 + 1) => splitLeft z ⟨i.val, by omega⟩)
          have h1 : (∑ j : Fin n, splitLeft z j) =
              ∑ i : Fin (n - 1 + 1), splitLeft z ⟨i.val, by omega⟩ :=
            Finset.sum_bij (fun j _ => ⟨j.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
              (fun a b _ _ h => Fin.ext (by have := congrArg Fin.val h; simp at this; exact this))
              (fun i _ => ⟨⟨i.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
          rw [h1, this]; rfl
        have hlast : 0 ≤ splitLeft z ⟨n - 1, by omega⟩ := hz_nn _
        linarith [hz_sl]
      refine ⟨u, hu_mem, ?_⟩
      have hL : splitLeft (transportSimplexLM n hn u + transportSimplexOffset n hn) = splitLeft z := by
        ext j
        simp only [splitLeft_add, transportSimplexLM, LinearMap.coe_mk, AddHom.coe_mk,
          splitLeft_joinVec, transportSimplexOffset, Pi.add_apply, transportSimplexVec,
          stdBasis_apply]
        by_cases hj : j.val < n - 1
        · rw [dite_eq_left hj, ite_eq_right (fin_ne_mk (by omega : j.val ≠ n - 1)), add_zero]
        · have hjeq : j = ⟨n - 1, by omega⟩ := Fin.ext (by simp; omega)
          have hsum_split : (∑ k : Fin n, splitLeft z k) =
              (∑ i : Fin (n - 1), u i) + splitLeft z ⟨n - 1, by omega⟩ := by
            have := Fin.sum_univ_castSucc
              (fun i : Fin (n - 1 + 1) => splitLeft z ⟨i.val, by omega⟩)
            have h1 : (∑ k : Fin n, splitLeft z k) =
                ∑ i : Fin (n - 1 + 1), splitLeft z ⟨i.val, by omega⟩ :=
              Finset.sum_bij (fun k _ => ⟨k.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
                (fun a b _ _ h => Fin.ext (by have := congrArg Fin.val h; simp at this; exact this))
                (fun i _ => ⟨⟨i.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
            rw [h1, this]; rfl
          rw [dite_eq_right hj, ite_eq_left hjeq, hjeq]; linarith [hz_sl]
      have hR : splitRight (transportSimplexLM n hn u + transportSimplexOffset n hn) =
          splitRight z := by
        ext j
        have hp1 := hpair u j
        have hp2 := hz_pair j
        have hlj := congrFun hL j
        linarith
      ext k; induction k using Fin.addCases with
      | left j => exact congrFun hL j
      | right j => exact congrFun hR j
  · ext i
    have hL := congrFun (congrArg splitLeft h) ⟨i.val, by omega⟩
    simp only [splitLeft_add, transportSimplexLM, LinearMap.coe_mk, AddHom.coe_mk,
      splitLeft_joinVec, Pi.add_apply, transportSimplexVec, i.isLt, ↓reduceDIte] at hL
    exact add_right_cancel hL

/-- Item sites `X = V(P_{n-2}) ⊆ ℚ^{n-2}` (`|X| = n`) from BB23 Lemma 9 (`n ≥ 5`). -/
noncomputable def partitionSite (n : ℕ) (_hn : 5 ≤ n) (j : Fin n) : Fin (n - 2) → ℚ :=
  if hj : j.val < n - 1 then piNMLM (n - 2) (n - 1) (stdBasis ⟨j.val, hj⟩) else 0

/-- Linear projection `π_X : ℚ^{n+n} →ₗ ℚ^{(n-2)+(n-2)}` mapping `transportPoly n` onto
the fixed-shape partition polytope `P(X, 2, (1, n - 1))`. -/
noncomputable def partitionProjLM (n : ℕ) (hn : 5 ≤ n) :
    (Fin (n + n) → ℚ) →ₗ[ℚ] (Fin ((n - 2) + (n - 2)) → ℚ) where
  toFun z := joinVec
    (∑ j : Fin n, splitLeft z j • partitionSite n hn j)
    (∑ j : Fin n, splitRight z j • partitionSite n hn j)
  map_add' z1 z2 := by
    ext k
    induction k using Fin.addCases with
    | left j =>
      simp only [joinVec, Fin.addCases_left, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, splitLeft_add, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ => by ring
    | right j =>
      simp only [joinVec, Fin.addCases_right, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, splitRight_add, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ => by ring
  map_smul' c z := by
    ext k
    induction k using Fin.addCases with
    | left j =>
      simp only [joinVec, Fin.addCases_left, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
        RingHom.id_apply, Finset.mul_sum, splitLeft_smul]
      exact Finset.sum_congr rfl fun t _ => by ring
    | right j =>
      simp only [joinVec, Fin.addCases_right, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
        RingHom.id_apply, Finset.mul_sum, splitRight_smul]
      exact Finset.sum_congr rfl fun t _ => by ring

/-- The fixed-shape partition polytope `P(X, 2, (1, n - 1))` from BB23 Lemma 9 (`n ≥ 5`). -/
noncomputable def partitionPoly (n : ℕ) (hn : 5 ≤ n) :
    Set (Fin ((n - 2) + (n - 2)) → ℚ) :=
  partitionProjLM n hn '' transportPoly n

private noncomputable def partitionIsoLM (n : ℕ) (_hn : 5 ≤ n) :
    (Fin (n - 2) → ℚ) →ₗ[ℚ] (Fin ((n - 2) + (n - 2)) → ℚ) where
  toFun c := joinVec c (-c)
  map_add' a b := by
    ext k; induction k using Fin.addCases with
    | left j => simp [joinVec]
    | right j => simp only [joinVec, Fin.addCases_right, Pi.add_apply, Pi.neg_apply]; ring
  map_smul' r a := by
    ext k; induction k using Fin.addCases with
    | left j => simp [joinVec]
    | right j => simp only [joinVec, Fin.addCases_right, Pi.smul_apply, Pi.neg_apply,
      smul_eq_mul, RingHom.id_apply]; ring

private noncomputable def partitionIsoOffset (n : ℕ) (hn : 5 ≤ n) :
    Fin ((n - 2) + (n - 2)) → ℚ :=
  joinVec 0 (∑ j : Fin n, partitionSite n hn j)

private theorem partitionProj_commutes {n : ℕ} (hn : 5 ≤ n) (u : Fin (n - 1) → ℚ) :
    partitionProjLM n hn (transportSimplexLM n hn u) =
      partitionIsoLM n hn (piNMLM (n - 2) (n - 1) u) ∧
    partitionProjLM n hn (transportSimplexOffset n hn) = partitionIsoOffset n hn := by
  have hL : (∑ j : Fin n, transportSimplexVec n hn u j • partitionSite n hn j) =
      piNMLM (n - 2) (n - 1) u := by
    have hsplit : (∑ j : Fin n, transportSimplexVec n hn u j • partitionSite n hn j) =
        ∑ i : Fin (n - 1 + 1),
          transportSimplexVec n hn u ⟨i.val, by omega⟩ • partitionSite n hn ⟨i.val, by omega⟩ :=
      Finset.sum_bij (fun j _ => ⟨j.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
        (fun a b _ _ h => Fin.ext (by have := congrArg Fin.val h; simp at this; exact this))
        (fun i _ => ⟨⟨i.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
    rw [hsplit, Fin.sum_univ_castSucc]
    have hlast : partitionSite n hn ⟨(Fin.last (n - 1)).val, by omega⟩ = 0 := by
      dsimp [partitionSite]; rw [dite_eq_right (by simp)]
    rw [hlast, smul_zero, add_zero]
    have hfirst : (∑ i : Fin (n - 1),
        transportSimplexVec n hn u ⟨i.castSucc.val, by omega⟩ •
          partitionSite n hn ⟨i.castSucc.val, by omega⟩) =
        ∑ i : Fin (n - 1), u i • piNMLM (n - 2) (n - 1) (stdBasis i) :=
      Finset.sum_congr rfl fun i _ => by
        have hi : i.castSucc.val < n - 1 := by simp [i.isLt]
        dsimp only [transportSimplexVec, partitionSite]
        rw [dite_eq_left hi, dite_eq_left hi,
          show (⟨i.castSucc.val, hi⟩ : Fin (n - 1)) = i from Fin.ext (by simp)]
    rw [hfirst]
    have hu_eq : u = ∑ i : Fin (n - 1), u i • stdBasis i := by
      ext j; simp [Finset.sum_apply, stdBasis_apply]
    conv_rhs => rw [hu_eq]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_smul (piNMLM (n - 2) (n - 1)) (u i) (stdBasis i)).symm
  refine ⟨?_, ?_⟩
  · ext k
    simp only [partitionProjLM, LinearMap.coe_mk, AddHom.coe_mk, splitLeft_joinVec,
      splitRight_joinVec, transportSimplexLM, partitionIsoLM]
    induction k using Fin.addCases with
    | left i => simp only [joinVec, Fin.addCases_left]; rw [hL]
    | right i =>
      simp only [joinVec, Fin.addCases_right, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]
      rw [hL]
  · ext k
    have hl0 : (∑ j : Fin n, splitLeft (transportSimplexOffset n hn) j • partitionSite n hn j) =
        0 := by
      rw [Finset.sum_eq_single ⟨n - 1, by omega⟩]
      · have hnot : ¬ (⟨n - 1, by omega⟩ : Fin n).val < n - 1 := by simp
        dsimp [partitionSite]; rw [dite_eq_right hnot, smul_zero]
      · intro j _ hjn
        have hj : splitLeft (transportSimplexOffset n hn) j = 0 := by
          simp [transportSimplexOffset, splitLeft_joinVec, stdBasis_apply, hjn]
        rw [hj, zero_smul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hr_eq : (∑ j : Fin n, splitRight (transportSimplexOffset n hn) j • partitionSite n hn j) =
        ∑ j : Fin n, partitionSite n hn j :=
      Finset.sum_congr rfl fun j _ => by
        by_cases hj : j = ⟨n - 1, by omega⟩
        · subst hj
          have hnot : ¬ (⟨n - 1, by omega⟩ : Fin n).val < n - 1 := by simp
          dsimp [partitionSite]; rw [dite_eq_right hnot, smul_zero]
        · have hj1 : splitRight (transportSimplexOffset n hn) j = 1 := by
            simp [transportSimplexOffset, splitRight_joinVec, stdBasis_apply, hj]
          rw [hj1, one_smul]
    induction k using Fin.addCases with
    | left i =>
      simp only [partitionProjLM, LinearMap.coe_mk, AddHom.coe_mk, partitionIsoOffset,
        joinVec, Fin.addCases_left, hl0]
    | right i =>
      simp only [partitionProjLM, LinearMap.coe_mk, AddHom.coe_mk, partitionIsoOffset,
        joinVec, Fin.addCases_right, hr_eq]

/-- **BB23 Lemma 9 (Fixed-Shape Partition Polytopes):** For all `n ≥ 5`, the fixed-shape
partition polytope `partitionPoly n hn` (`P(X, 2, (1, n - 1))`) fails to inherit all its circuits
from the `k = 2, κ = (1, n - 1)` transportation polytope `transportPoly n` under
`partitionProjLM n hn`. -/
theorem lemma9_partitionPoly_noninherited {n : ℕ} (hn : 5 ≤ n) :
    IsRationalPolyhedron (transportPoly n) ∧
    (transportPoly n).Nonempty ∧
    IsRationalPolyhedron (partitionPoly n hn) ∧
    (partitionPoly n hn).Nonempty ∧
    ∃ g : Fin ((n - 2) + (n - 2)) → ℚ,
      IsPolyCircuit (partitionPoly n hn) g ∧
      g ∉ partitionProjLM n hn '' {c | IsPolyCircuit (transportPoly n) c} := by
  have hd : 3 ≤ n - 2 := by omega
  have hm : (n - 2) + 1 ≤ n - 1 := by omega
  have hT_rat : IsRationalPolyhedron (transportPoly n) :=
    transportSys_poly (by omega : 1 ≤ n) ▸ (transportSys n).isRationalPolyhedron
  have hS_rat : IsRationalPolyhedron (unitSimplex (n - 1)) :=
    unitSimplexSys_poly (n - 1) ▸ (unitSimplexSys (n - 1)).isRationalPolyhedron
  have hPolyP_rat : IsRationalPolyhedron (polyP (n - 2)) :=
    (polyPSys (n - 2)).isRationalPolyhedron
  have hT_iso := transportSimplex_affIso hn
  have hT_ne : (transportPoly n).Nonempty := by
    rw [← hT_iso.1]
    exact Set.Nonempty.image _ (unitSimplex_bounded_nonempty (n - 1)).2
  have hP_aff_img :
      (fun c => partitionIsoLM n hn c + partitionIsoOffset n hn) '' polyP (n - 2) =
        partitionPoly n hn := by
    rw [← piNM_unitSimplex_eq hd hm]
    rw [partitionPoly, ← hT_iso.1]
    ext w
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      refine ⟨_, ⟨u, hu, rfl⟩, ?_⟩
      have hc := partitionProj_commutes hn u
      rw [map_add, hc.1, hc.2]
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      refine ⟨piNMLM (n - 2) (n - 1) u, ⟨u, hu, rfl⟩, ?_⟩
      have hc := partitionProj_commutes hn u
      rw [map_add, hc.1, hc.2]
  have hP_inj : Set.InjOn (fun c => partitionIsoLM n hn c + partitionIsoOffset n hn)
      (polyP (n - 2)) := by
    intro a _ b _ heq
    have hL := congrArg splitLeft heq
    simpa [partitionIsoLM, partitionIsoOffset, splitLeft_add, splitLeft_joinVec] using hL
  have hP_rat : IsRationalPolyhedron (partitionPoly n hn) := by
    obtain ⟨m0, M0, r0, hpolyP⟩ := hPolyP_rat
    let d := n - 2
    let S_sum := ∑ j : Fin n, partitionSite n hn j
    let M : Matrix (Fin (m0 + d + d)) (Fin (d + d)) ℚ := Matrix.of fun row col =>
      if hrow : row.val < m0 then
        if _hcol : col.val < d then M0 ⟨row.val, hrow⟩ ⟨col.val, _hcol⟩ else 0
      else if _hrow2 : row.val < m0 + d then
        let i := row.val - m0
        if col.val = i ∨ col.val = d + i then 1 else 0
      else
        let i := row.val - (m0 + d)
        if col.val = i ∨ col.val = d + i then (-1) else 0
    let r : Fin (m0 + d + d) → ℚ := fun row =>
      if hrow : row.val < m0 then r0 ⟨row.val, hrow⟩
      else if _hrow2 : row.val < m0 + d then S_sum ⟨row.val - m0, by omega⟩
      else -S_sum ⟨row.val - (m0 + d), by omega⟩
    have hrow_lt : ∀ (k : Fin m0) (w : Fin (d + d) → ℚ),
        (M *ᵥ w) ⟨k.val, by omega⟩ = (M0 *ᵥ splitLeft w) k ∧
        r ⟨k.val, by omega⟩ = r0 k := fun k w => by
      refine ⟨?_, by dsimp [r]; rw [dite_eq_left k.isLt]⟩
      change (∑ col : Fin (d + d), M ⟨k.val, by omega⟩ col * w col) = _
      rw [Fin.sum_univ_add]
      have s1 : (∑ i : Fin d, M ⟨k.val, by omega⟩ (Fin.castAdd d i) * w (Fin.castAdd d i)) =
          (M0 *ᵥ splitLeft w) k :=
        Finset.sum_congr rfl fun i _ => by
          dsimp only [M, Matrix.of_apply, Fin.val_castAdd]
          rw [dite_eq_left k.isLt, dite_eq_left i.isLt]; rfl
      have s2 : (∑ i : Fin d, M ⟨k.val, by omega⟩ (Fin.natAdd d i) * w (Fin.natAdd d i)) = 0 :=
        Finset.sum_eq_zero fun i _ => by
          dsimp only [M, Matrix.of_apply, Fin.val_natAdd]
          rw [dite_eq_left k.isLt, dite_eq_right (by omega), zero_mul]
      rw [s1, s2, add_zero]
    have hrow_mid : ∀ (i : Fin d) (w : Fin (d + d) → ℚ),
        (M *ᵥ w) ⟨m0 + i.val, by omega⟩ = splitLeft w i + splitRight w i ∧
        r ⟨m0 + i.val, by omega⟩ = S_sum i := fun i w => by
      have h1 : ¬ m0 + i.val < m0 := by omega
      have h2 : m0 + i.val < m0 + d := by omega
      refine ⟨?_, by
        dsimp [r]; rw [dite_eq_right h1, dite_eq_left h2]
        exact congrArg S_sum (Fin.ext (by simp))⟩
      change (∑ col : Fin (d + d), M ⟨m0 + i.val, by omega⟩ col * w col) = _
      rw [Fin.sum_univ_add]
      have s1 : (∑ j : Fin d, M ⟨m0 + i.val, by omega⟩ (Fin.castAdd d j) * w (Fin.castAdd d j)) =
          splitLeft w i := by
        rw [Finset.sum_eq_single i]
        · dsimp only [M, Matrix.of_apply, Fin.val_castAdd]
          rw [dite_eq_right h1, dite_eq_left h2, ite_eq_left (Or.inl (by simp)), one_mul]; rfl
        · intro j _ hji
          have hjne : j.val ≠ i.val := fun h => hji (Fin.ext h)
          dsimp only [M, Matrix.of_apply, Fin.val_castAdd]
          rw [dite_eq_right h1, dite_eq_left h2, ite_eq_right (by simp; omega), zero_mul]
        · intro h; exact absurd (Finset.mem_univ i) h
      have s2 : (∑ j : Fin d, M ⟨m0 + i.val, by omega⟩ (Fin.natAdd d j) * w (Fin.natAdd d j)) =
          splitRight w i := by
        rw [Finset.sum_eq_single i]
        · dsimp only [M, Matrix.of_apply, Fin.val_natAdd]
          rw [dite_eq_right h1, dite_eq_left h2, ite_eq_left (Or.inr (by simp)), one_mul]; rfl
        · intro j _ hji
          have hjne : j.val ≠ i.val := fun h => hji (Fin.ext h)
          dsimp only [M, Matrix.of_apply, Fin.val_natAdd]
          rw [dite_eq_right h1, dite_eq_left h2, ite_eq_right (by simp; omega), zero_mul]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [s1, s2]
    have hrow_hi : ∀ (i : Fin d) (w : Fin (d + d) → ℚ),
        (M *ᵥ w) ⟨m0 + d + i.val, by omega⟩ = -(splitLeft w i + splitRight w i) ∧
        r ⟨m0 + d + i.val, by omega⟩ = -S_sum i := fun i w => by
      have h1 : ¬ m0 + d + i.val < m0 := by omega
      have h2 : ¬ m0 + d + i.val < m0 + d := by omega
      refine ⟨?_, by
        dsimp [r]; rw [dite_eq_right h1, dite_eq_right h2]
        exact congrArg (fun k => -S_sum k) (Fin.ext (by simp))⟩
      change (∑ col : Fin (d + d), M ⟨m0 + d + i.val, by omega⟩ col * w col) = _
      rw [Fin.sum_univ_add]
      have s1 : (∑ j : Fin d, M ⟨m0 + d + i.val, by omega⟩ (Fin.castAdd d j) * w (Fin.castAdd d j)) =
          -splitLeft w i := by
        rw [Finset.sum_eq_single i]
        · dsimp only [M, Matrix.of_apply, Fin.val_castAdd]
          rw [dite_eq_right h1, dite_eq_right h2, ite_eq_left (Or.inl (by simp)), neg_one_mul]
          rfl
        · intro j _ hji
          have hjne : j.val ≠ i.val := fun h => hji (Fin.ext h)
          dsimp only [M, Matrix.of_apply, Fin.val_castAdd]
          rw [dite_eq_right h1, dite_eq_right h2, ite_eq_right (by simp; omega), zero_mul]
        · intro h; exact absurd (Finset.mem_univ i) h
      have s2 : (∑ j : Fin d, M ⟨m0 + d + i.val, by omega⟩ (Fin.natAdd d j) * w (Fin.natAdd d j)) =
          -splitRight w i := by
        rw [Finset.sum_eq_single i]
        · dsimp only [M, Matrix.of_apply, Fin.val_natAdd]
          rw [dite_eq_right h1, dite_eq_right h2, ite_eq_left (Or.inr (by simp)), neg_one_mul]
          rfl
        · intro j _ hji
          have hjne : j.val ≠ i.val := fun h => hji (Fin.ext h)
          dsimp only [M, Matrix.of_apply, Fin.val_natAdd]
          rw [dite_eq_right h1, dite_eq_right h2, ite_eq_right (by simp; omega), zero_mul]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [s1, s2]; ring
    refine ⟨m0 + d + d, M, r, ?_⟩
    rw [← hP_aff_img]
    ext w
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨c, hcP, rfl⟩ row
      let w0 := partitionIsoLM n hn c + partitionIsoOffset n hn
      have hcM : ∀ k : Fin m0, (M0 *ᵥ c) k ≤ r0 k := by
        rw [hpolyP] at hcP; exact hcP
      have hL : splitLeft w0 = c := by
        simp [w0, partitionIsoLM, partitionIsoOffset, splitLeft_add, splitLeft_joinVec]
      have hR : splitRight w0 = S_sum - c := by
        ext i; simp only [w0, partitionIsoLM, LinearMap.coe_mk, AddHom.coe_mk, partitionIsoOffset,
          splitRight_add, splitRight_joinVec, Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
        dsimp only [S_sum]; ring
      by_cases h1 : row.val < m0
      · have hreq : row = ⟨row.val, by omega⟩ := rfl
        rw [hreq, (hrow_lt ⟨row.val, h1⟩ w0).1, (hrow_lt ⟨row.val, h1⟩ w0).2, hL]
        exact hcM ⟨row.val, h1⟩
      · by_cases h2 : row.val < m0 + d
        · let i : Fin d := ⟨row.val - m0, by omega⟩
          have hreq : row = ⟨m0 + i.val, by omega⟩ := Fin.ext (by simp [i]; omega)
          rw [hreq, (hrow_mid i w0).1, (hrow_mid i w0).2, hL, hR]
          simp
        · let i : Fin d := ⟨row.val - (m0 + d), by omega⟩
          have hreq : row = ⟨m0 + d + i.val, by omega⟩ := Fin.ext (by simp [i]; omega)
          rw [hreq, (hrow_hi i w0).1, (hrow_hi i w0).2, hL, hR]
          simp
    · intro hw
      refine ⟨splitLeft w, ?_, ?_⟩
      · rw [hpolyP]
        intro k
        have hk := hw ⟨k.val, by omega⟩
        rw [(hrow_lt k w).1, (hrow_lt k w).2] at hk
        exact hk
      · have hpair : ∀ i : Fin d, splitLeft w i + splitRight w i = S_sum i := fun i => by
          have hup := hw ⟨m0 + i.val, by omega⟩
          have hlo := hw ⟨m0 + d + i.val, by omega⟩
          rw [(hrow_mid i w).1, (hrow_mid i w).2] at hup
          rw [(hrow_hi i w).1, (hrow_hi i w).2] at hlo
          linarith
        ext k; induction k using Fin.addCases with
        | left i => simp [partitionIsoLM, partitionIsoOffset, joinVec, splitLeft]
        | right i =>
          simp only [Pi.add_apply, partitionIsoLM, LinearMap.coe_mk, AddHom.coe_mk,
            partitionIsoOffset, joinVec, Fin.addCases_right, Pi.neg_apply]
          change -splitLeft w i + S_sum i = w (Fin.natAdd d i)
          have h := hpair i; change splitLeft w i + w (Fin.natAdd d i) = S_sum i at h
          linarith
  have hP_ne : (partitionPoly n hn).Nonempty :=
    hP_aff_img ▸ Set.Nonempty.image _ (polyP_bounded_nonempty hd).2
  have hL2_T := lemma2_affIso_circuits hS_rat
    (unitSimplex_bounded_nonempty (n - 1)).2 hT_rat hT_ne
    (transportSimplexLM n hn) (transportSimplexOffset n hn) hT_iso.1 hT_iso.2
  have hL2_P := lemma2_affIso_circuits hPolyP_rat
    (polyP_bounded_nonempty hd).2 hP_rat hP_ne
    (partitionIsoLM n hn) (partitionIsoOffset n hn) hP_aff_img hP_inj
  refine ⟨hT_rat, hT_ne, hP_rat, hP_ne, partitionIsoLM n hn (stdBasis ⟨2, by omega⟩),
    hL2_P.2.2.1 _ (e2_isCircuit_polyP hd), ?_⟩
  rintro ⟨c, hcT, hce⟩
  rcases hL2_T.2.2.2 c hcT with ⟨g0, hg0_S, rfl⟩
  have hcomm := (partitionProj_commutes hn g0).1
  rw [hcomm] at hce
  have hsplit := congrArg splitLeft hce
  simp only [partitionIsoLM, LinearMap.coe_mk, AddHom.coe_mk, splitLeft_joinVec] at hsplit
  exact e2_not_mem_piNM_unitSimplex_circuits hd hm ⟨g0, hg0_S, hsplit⟩

end FixedShapePartitionPolytopes

end PNP.BB23ParametricAndDisjointConstructionsCore

