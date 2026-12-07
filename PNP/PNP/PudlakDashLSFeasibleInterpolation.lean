/-
Copyright (c) 2026 Josh Liebow-Feeser.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import PNP.LSPlusSemidefiniteCore
import PNP.CuttingPlanesRealInterpolationCore
import PNP.PudlakCuttingPlanesLowerBound

/-!
# Pudlák (1999) & Dash (2002 / 2005; 2010) Lovász–Schrijver `LS₀` Feasible Interpolation

This module develops monotone real feasible interpolation and unsatisfiability-certificate
extraction for Cutting Planes with branching and split cuts (`LS0SplitDAGProof`) and
unrestricted pure Lovász–Schrijver `N₀` DAG proofs (`PureLS0DAGProof`):

1. **Pudlák (1999) & Dash (2002 / 2005; 2010) `LS₀` + Split-Cut Monotone Real Interpolation
   (`ls0SplitDAG_to_monotone_real_interpolant`, `pureLS0DAG_to_monotone_real_interpolant`,
   `ls0SplitDAG_to_monotone_real_unsatCert`, `pureLS0DAG_to_monotone_real_unsatCert`):**
   - Decomposes rational linear inequalities `l : QLineq (nA + nB + nZ)` into private-`A`,
     private-`B`, and shared-`Z` sums (`qLineqX`, `qLineqY`, `qLineqZ`).
   - Defines `IsSplitLocalStep` / `IsSplitLocalProof`: arbitrary `add`, `scale`, `cgDiv`,
     and unrestricted `branchVar` on ALL variables (private `X`, private `Y`, and shared `Z`!)
     plus Chvátal–Gomory / Gomory split cuts supported within `X` or `Y`.
   - In particular, **every** `PureLS0DAGProof` is unconditionally split-local
     (`pureLS0DAG_isSplitLocal`).
   - Extracts an explicit `AllBinaryMRC`, `WellFormed` fan-in-`2` `MonotoneRealCircuit nZ`
     of size `≤ max 2 (max maxZLiterals_A maxZLiterals_B) * π.size + 1` separating
     `Sat(A)` from `Sat(B)` under `S.zPosOnlyInA ∨ S.zNegOnlyInB`, plus partitioned
     `IsRealUnsatCertificate` extraction (`ls0SplitDAG_to_monotone_real_unsatCert`,
     `pureLS0DAG_to_monotone_real_unsatCert`).
   - Companion modules `PNP.DashLSPlusSDPInterpolation` and `PNP.LovaszThetaSDPInterpolation`
     extend this theory to split-local semidefinite `LS₊` monotone real interpolation,
     unrestricted `0`- and `1`-round `LS`/`LS₊` monotone LP/SDP interpolation via Dash's
     Product-Matrix Gluing, and the explicit `O(n²)` Lovász `ϑ` SDP separation.

## References

- Pavel Pudlák (1999), "On the complexity of the propositional calculus", in *Sets and Proofs*,
  London Mathematical Society Lecture Note Series 258, Cambridge University Press, 1999,
  pp. 197–218.
- Sanjeeb Dash (2002 / 2005), *IPCO 2002* / *Math. Oper. Res.* 30(3):678–700, 2005,
  `doi:10.1287/moor.1050.0151`.
- Sanjeeb Dash (2010), *Oper. Res. Lett.* 38(2):109–114, 2010.
-/

namespace PNP.PudlakDashLSFeasibleInterpolation

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.MonotoneKWAndRazborovBarrier
open PNP.PudlakRealMonotoneCore
open PNP.MonotoneUnsatCertificateCore
open PNP.PudlakCuttingPlanesLowerBound
open PNP.CuttingPlanesRealInterpolationCore
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons)
open PNP.ChvatalGomoryRankCore (PolySystem InUnitCube FracSol IntSol cpHoldsQ cpLhsQ cnfToPolySystem)
open PNP.LSAndLSPlusDAGProofCore
open PNP.LovaszSchrijverPSDCore
open PNP.LSPlusProtectionAndPHPLowerBound (IsRatSOSPSD quadForm bilinForm prodMomentMat prodMomentMat_psd)
open PNP.CliqueCardinalityLSPlusSeparation
open PNP.LSPlusSemidefiniteCore

private theorem qSum_nil {α : Type} (f : α → ℚ) : qSum [] f = 0 := rfl

private theorem qSum_cons {α : Type} (x : α) (xs : List α) (f : α → ℚ) :
    qSum (x :: xs) f = f x + qSum xs f := rfl

private theorem qSum_append {α : Type} (xs ys : List α) (f : α → ℚ) :
    qSum (xs ++ ys) f = qSum xs f + qSum ys f := by
  induction xs with
  | nil => simp [qSum_nil]
  | cons a rest ih => rw [List.cons_append, qSum_cons, qSum_cons, ih]; ring

private theorem qSum_singleton {α : Type} (x : α) (f : α → ℚ) : qSum [x] f = f x := by
  simp [qSum_cons, qSum_nil]

private theorem qSum_congr {α : Type} {xs : List α} {f g : α → ℚ}
    (h : ∀ x ∈ xs, f x = g x) : qSum xs f = qSum xs g := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
      rw [qSum_cons, qSum_cons, h a List.mem_cons_self,
        ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

private theorem qSum_add {α : Type} (xs : List α) (f g : α → ℚ) :
    qSum xs (fun x => f x + g x) = qSum xs f + qSum xs g := by
  induction xs with
  | nil => simp [qSum_nil]
  | cons a rest ih => rw [qSum_cons, qSum_cons, qSum_cons, ih]; ring

private theorem qSum_mul_left {α : Type} (c : ℚ) (xs : List α) (f : α → ℚ) :
    qSum xs (fun x => c * f x) = c * qSum xs f := by
  induction xs with
  | nil => simp [qSum_nil]
  | cons a rest ih => rw [qSum_cons, qSum_cons, ih]; ring

private theorem qSum_zero_of_all {α : Type} {xs : List α} {f : α → ℚ}
    (h : ∀ x ∈ xs, f x = 0) : qSum xs f = 0 := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
      rw [qSum_cons, h a List.mem_cons_self, zero_add]
      exact ih (fun b hb => h b (List.mem_cons_of_mem _ hb))

private theorem qSum_ite_eq_of_nodup {α : Type} [DecidableEq α]
    {xs : List α} (hnd : xs.Nodup) {i₀ : α} (hmem : i₀ ∈ xs) (val : ℚ) :
    qSum xs (fun i => if i = i₀ then val else 0) = val := by
  induction xs with
  | nil => cases hmem
  | cons a rest ih =>
      rw [List.nodup_cons] at hnd
      rw [qSum_cons]
      by_cases ha : a = i₀
      · subst ha
        have h0 : qSum rest (fun i => if i = a then val else 0) = 0 :=
          qSum_zero_of_all fun j hj => by
            have hne : j ≠ a := fun e => hnd.1 (e ▸ hj)
            simp [hne]
        simp [h0]
      · have hmem' : i₀ ∈ rest := by
          rcases List.mem_cons.mp hmem with h1 | h2
          · exact False.elim (ha h1.symm)
          · exact h2
        simp [ha, ih hnd.2 hmem']

private theorem intSum_zero_of_all {α : Type} {xs : List α} {f : α → Int}
    (h : ∀ x ∈ xs, f x = 0) : intSum xs f = 0 := by
  induction xs with
  | nil => exact intSum_nil f
  | cons a rest ih =>
      rw [intSum_cons, h a List.mem_cons_self, Int.zero_add]
      exact ih (fun b hb => h b (List.mem_cons_of_mem _ hb))

private theorem qSum_int_cast {α : Type} (xs : List α) (g : α → Int) :
    qSum xs (fun a => (g a : ℚ)) = ((intSum xs g : Int) : ℚ) := by
  induction xs with
  | nil => simp [qSum_nil, intSum_nil]
  | cons a rest ih => rw [qSum_cons, intSum_cons, ih]; push_cast; ring

private theorem getD_append_left {α : Type} {l₁ l₂ : List α} {i : Nat}
    (hi : i < l₁.length) (d : α) : (l₁ ++ l₂).getD i d = l₁.getD i d := by
  simp [List.getD, List.getElem?_append_left hi]

private theorem getD_append_right_eq {α : Type} (l₁ : List α) (x d : α) :
    (l₁ ++ [x]).getD l₁.length d = x := by
  simp [List.getD]

private theorem add_mono_rat_local (a₁ a₂ b₁ b₂ : ℚ) (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    a₁ + b₁ ≤ a₂ + b₂ := add_le_add ha hb

private theorem floor_div_mono_rat_local {d : ℚ} (hd : 0 < d) (a b : ℚ) (hab : a ≤ b) :
    ((⌊a / d⌋ : Int) : ℚ) ≤ ((⌊b / d⌋ : Int) : ℚ) := by
  exact_mod_cast Int.floor_mono (div_le_div_of_nonneg_right hab (le_of_lt hd))

/-! ## Section 1: Rational `X / Y / Z` Split Algebra for `QLineq` -/

/-- Private `A`-block (`x`) rational sum of `l : QLineq (nA + nB + nZ)`. -/
def qLineqX {nA nB nZ : Nat} (l : QLineq (nA + nB + nZ)) (x : Assignment nA) : ℚ :=
  qSum (List.finRange nA) (fun i => if x i then l.coeffs (splitVarX nA nB nZ i) else 0)

/-- Private `B`-block (`y`) rational sum of `l : QLineq (nA + nB + nZ)`. -/
def qLineqY {nA nB nZ : Nat} (l : QLineq (nA + nB + nZ)) (y : Assignment nB) : ℚ :=
  qSum (List.finRange nB) (fun j => if y j then l.coeffs (splitVarY nA nB nZ j) else 0)

/-- Shared `Z`-block (`z`) rational sum of `l : QLineq (nA + nB + nZ)`. -/
def qLineqZ {nA nB nZ : Nat} (l : QLineq (nA + nB + nZ)) (z : Assignment nZ) : ℚ :=
  qSum (List.finRange nZ) (fun k => if z k then l.coeffs (splitVarZ nA nB nZ k) else 0)

private theorem qSum_finRange_eq_sum {m : Nat} (f : Fin m → ℚ) :
    qSum (List.finRange m) f = ∑ i : Fin m, f i := by
  induction m with
  | zero => simp [qSum_nil]
  | succ m ih =>
      rw [List.finRange_succ_last, qSum_append, qSum_singleton, Fin.sum_univ_castSucc]
      congr 1
      have hmap : qSum (List.map Fin.castSucc (List.finRange m)) f =
          qSum (List.finRange m) (fun i => f i.castSucc) := by
        clear ih
        induction List.finRange m with
        | nil => rfl
        | cons a rest ih2 => simp [qSum_cons, ih2]
      rw [hmap, ih]

private theorem qSum_finRange_split {m k : Nat} (f : Fin (m + k) → ℚ) :
    qSum (List.finRange (m + k)) f =
      qSum (List.finRange m) (fun i => f ⟨i.val, by omega⟩) +
        qSum (List.finRange k) (fun j => f ⟨m + j.val, by omega⟩) := by
  rw [qSum_finRange_eq_sum, qSum_finRange_eq_sum, qSum_finRange_eq_sum, Fin.sum_univ_add]
  rfl

/-- Evaluating `l.evalBool (splitAssign x y z)` splits additively into `X + Y + Z`. -/
theorem qLineq_evalBool_splitAssign {nA nB nZ : Nat} (l : QLineq (nA + nB + nZ))
    (x : Assignment nA) (y : Assignment nB) (z : Assignment nZ) :
    l.evalBool (splitAssign x y z) = qLineqX l x + qLineqY l y + qLineqZ l z := by
  dsimp only [QLineq.evalBool, qLineqX, qLineqY, qLineqZ]
  rw [qSum_finRange_split, qSum_finRange_split]
  have hx : qSum (List.finRange nA) (fun i =>
      if splitAssign x y z ⟨i.val, by omega⟩ then l.coeffs ⟨i.val, by omega⟩ else 0) =
      qSum (List.finRange nA) (fun i => if x i then l.coeffs (splitVarX nA nB nZ i) else 0) :=
    qSum_congr fun i _ => by
      change (if splitAssign x y z (splitVarX nA nB nZ i) then
        l.coeffs (splitVarX nA nB nZ i) else 0) = _
      rw [splitAssign_varX]
  have hy : qSum (List.finRange nB) (fun j =>
      if splitAssign x y z ⟨nA + j.val, by omega⟩ then l.coeffs ⟨nA + j.val, by omega⟩ else 0) =
      qSum (List.finRange nB) (fun j => if y j then l.coeffs (splitVarY nA nB nZ j) else 0) :=
    qSum_congr fun j _ => by
      change (if splitAssign x y z (splitVarY nA nB nZ j) then
        l.coeffs (splitVarY nA nB nZ j) else 0) = _
      rw [splitAssign_varY]
  have hz : qSum (List.finRange nZ) (fun k =>
      if splitAssign x y z ⟨nA + nB + k.val, by omega⟩ then
        l.coeffs ⟨nA + nB + k.val, by omega⟩ else 0) =
      qSum (List.finRange nZ) (fun k => if z k then l.coeffs (splitVarZ nA nB nZ k) else 0) :=
    qSum_congr fun k _ => by
      change (if splitAssign x y z (splitVarZ nA nB nZ k) then
        l.coeffs (splitVarZ nA nB nZ k) else 0) = _
      rw [splitAssign_varZ]
  rw [hx, hy, hz]

private theorem qLineqX_add {nA nB nZ : Nat} (l₁ l₂ : QLineq (nA + nB + nZ)) (x : Assignment nA) :
    qLineqX (l₁.add l₂) x = qLineqX l₁ x + qLineqX l₂ x := by
  dsimp only [qLineqX, QLineq.add]; rw [← qSum_add]
  exact qSum_congr fun i _ => by cases x i <;> simp

private theorem qLineqY_add {nA nB nZ : Nat} (l₁ l₂ : QLineq (nA + nB + nZ)) (y : Assignment nB) :
    qLineqY (l₁.add l₂) y = qLineqY l₁ y + qLineqY l₂ y := by
  dsimp only [qLineqY, QLineq.add]; rw [← qSum_add]
  exact qSum_congr fun j _ => by cases y j <;> simp

private theorem qLineqZ_add {nA nB nZ : Nat} (l₁ l₂ : QLineq (nA + nB + nZ)) (z : Assignment nZ) :
    qLineqZ (l₁.add l₂) z = qLineqZ l₁ z + qLineqZ l₂ z := by
  dsimp only [qLineqZ, QLineq.add]; rw [← qSum_add]
  exact qSum_congr fun k _ => by cases z k <;> simp

private theorem qLineqX_scale {nA nB nZ : Nat} (c : ℚ) (l : QLineq (nA + nB + nZ))
    (x : Assignment nA) : qLineqX (l.scale c) x = c * qLineqX l x := by
  dsimp only [qLineqX, QLineq.scale]
  have h1 : qSum (List.finRange nA) (fun i =>
      if x i then c * l.coeffs (splitVarX nA nB nZ i) else 0) =
      qSum (List.finRange nA) (fun i => c * (if x i then l.coeffs (splitVarX nA nB nZ i) else 0)) :=
    qSum_congr fun i _ => by cases x i <;> simp
  rw [h1, qSum_mul_left]

private theorem qLineqY_scale {nA nB nZ : Nat} (c : ℚ) (l : QLineq (nA + nB + nZ))
    (y : Assignment nB) : qLineqY (l.scale c) y = c * qLineqY l y := by
  dsimp only [qLineqY, QLineq.scale]
  have h1 : qSum (List.finRange nB) (fun j =>
      if y j then c * l.coeffs (splitVarY nA nB nZ j) else 0) =
      qSum (List.finRange nB) (fun j => c * (if y j then l.coeffs (splitVarY nA nB nZ j) else 0)) :=
    qSum_congr fun j _ => by cases y j <;> simp
  rw [h1, qSum_mul_left]

private theorem qLineqZ_scale {nA nB nZ : Nat} (c : ℚ) (l : QLineq (nA + nB + nZ))
    (z : Assignment nZ) : qLineqZ (l.scale c) z = c * qLineqZ l z := by
  dsimp only [qLineqZ, QLineq.scale]
  have h1 : qSum (List.finRange nZ) (fun k =>
      if z k then c * l.coeffs (splitVarZ nA nB nZ k) else 0) =
      qSum (List.finRange nZ) (fun k => c * (if z k then l.coeffs (splitVarZ nA nB nZ k) else 0)) :=
    qSum_congr fun k _ => by cases z k <;> simp
  rw [h1, qSum_mul_left]

private theorem qLineqX_of_not_varX {nA nB nZ : Nat} (l : QLineq (nA + nB + nZ))
    (h : ∀ i : Fin nA, l.coeffs (splitVarX nA nB nZ i) = 0) (x : Assignment nA) :
    qLineqX l x = 0 :=
  qSum_zero_of_all fun i _ => by cases x i <;> simp [h i]

private theorem qLineqY_of_not_varY {nA nB nZ : Nat} (l : QLineq (nA + nB + nZ))
    (h : ∀ j : Fin nB, l.coeffs (splitVarY nA nB nZ j) = 0) (y : Assignment nB) :
    qLineqY l y = 0 :=
  qSum_zero_of_all fun j _ => by cases y j <;> simp [h j]

private theorem qLineqZ_of_not_varZ {nA nB nZ : Nat} (l : QLineq (nA + nB + nZ))
    (h : ∀ k : Fin nZ, l.coeffs (splitVarZ nA nB nZ k) = 0) (z : Assignment nZ) :
    qLineqZ l z = 0 :=
  qSum_zero_of_all fun k _ => by cases z k <;> simp [h k]

private theorem qLineqX_varNonneg {nA nB nZ : Nat} (v : Fin (nA + nB + nZ)) (x : Assignment nA) :
    qLineqX (.varNonneg v) x =
      if h : v.val < nA then if x ⟨v.val, h⟩ then 1 else 0 else 0 := by
  dsimp only [qLineqX, QLineq.varNonneg]
  by_cases h : v.val < nA
  · simp only [h, ↓reduceDIte]
    have hcon : qSum (List.finRange nA) (fun i =>
        if x i then (if splitVarX nA nB nZ i = v then (1 : ℚ) else 0) else 0) =
        qSum (List.finRange nA) (fun i =>
          if i = ⟨v.val, h⟩ then (if x ⟨v.val, h⟩ then (1 : ℚ) else 0) else 0) := by
      refine qSum_congr fun i _ => ?_
      by_cases hi : i = ⟨v.val, h⟩
      · subst hi; simp [show splitVarX nA nB nZ ⟨v.val, h⟩ = v from Fin.ext rfl]
      · have hne : splitVarX nA nB nZ i ≠ v := fun heq => by
          apply hi; apply Fin.ext
          change i.val = v.val
          exact congrArg Fin.val heq
        cases x i <;> simp [hi, hne]
    rw [hcon, qSum_ite_eq_of_nodup (List.nodup_finRange nA) (List.mem_finRange _)]
  · simp only [h, ↓reduceDIte]
    exact qSum_zero_of_all fun i _ => by
      have hne : splitVarX nA nB nZ i ≠ v := fun heq => h (heq ▸ i.isLt)
      cases x i <;> simp [hne]

private theorem qLineqY_varNonneg {nA nB nZ : Nat} (v : Fin (nA + nB + nZ)) (y : Assignment nB) :
    qLineqY (.varNonneg v) y =
      if h : nA ≤ v.val ∧ v.val < nA + nB then if y ⟨v.val - nA, by omega⟩ then 1 else 0
      else 0 := by
  dsimp only [qLineqY, QLineq.varNonneg]
  by_cases h : nA ≤ v.val ∧ v.val < nA + nB
  · have hcon : qSum (List.finRange nB) (fun j =>
        if y j then (if splitVarY nA nB nZ j = v then (1 : ℚ) else 0) else 0) =
        qSum (List.finRange nB) (fun j =>
          if j = ⟨v.val - nA, by omega⟩ then
            (if y ⟨v.val - nA, by omega⟩ then (1 : ℚ) else 0) else 0) := by
      refine qSum_congr fun j _ => ?_
      by_cases hj : j = ⟨v.val - nA, by omega⟩
      · subst hj
        have heq : splitVarY nA nB nZ ⟨v.val - nA, by omega⟩ = v := by
          apply Fin.ext; dsimp only [splitVarY]; omega
        simp [heq]
      · have hne : splitVarY nA nB nZ j ≠ v := fun heq => by
          apply hj; apply Fin.ext
          change j.val = v.val - nA
          have hval := congrArg Fin.val heq; dsimp only [splitVarY] at hval; omega
        cases y j <;> simp [hj, hne]
    rw [hcon, qSum_ite_eq_of_nodup (List.nodup_finRange nB) (List.mem_finRange _)]
    simp [h]
  · simp only [h, ↓reduceDIte]
    exact qSum_zero_of_all fun j _ => by
      have hne : splitVarY nA nB nZ j ≠ v := fun heq => by
        apply h; have := congrArg Fin.val heq; dsimp only [splitVarY] at this; omega
      cases y j <;> simp [hne]

private theorem qLineqZ_varNonneg {nA nB nZ : Nat} (v : Fin (nA + nB + nZ)) (z : Assignment nZ) :
    qLineqZ (.varNonneg v) z =
      if h : nA + nB ≤ v.val then if z ⟨v.val - (nA + nB), by omega⟩ then 1 else 0 else 0 := by
  dsimp only [qLineqZ, QLineq.varNonneg]
  by_cases h : nA + nB ≤ v.val
  · simp only [h, ↓reduceDIte]
    have hcon : qSum (List.finRange nZ) (fun k =>
        if z k then (if splitVarZ nA nB nZ k = v then (1 : ℚ) else 0) else 0) =
        qSum (List.finRange nZ) (fun k =>
          if k = ⟨v.val - (nA + nB), by omega⟩ then
            (if z ⟨v.val - (nA + nB), by omega⟩ then (1 : ℚ) else 0) else 0) := by
      refine qSum_congr fun k _ => ?_
      by_cases hk : k = ⟨v.val - (nA + nB), by omega⟩
      · subst hk
        have heq : splitVarZ nA nB nZ ⟨v.val - (nA + nB), by omega⟩ = v := by
          apply Fin.ext; dsimp only [splitVarZ]; omega
        simp [heq]
      · have hne : splitVarZ nA nB nZ k ≠ v := fun heq => by
          apply hk; apply Fin.ext
          change k.val = v.val - (nA + nB)
          have hval := congrArg Fin.val heq; dsimp only [splitVarZ] at hval; omega
        cases z k <;> simp [hk, hne]
    rw [hcon, qSum_ite_eq_of_nodup (List.nodup_finRange nZ) (List.mem_finRange _)]
  · simp only [h, ↓reduceDIte]
    exact qSum_zero_of_all fun k _ => by
      have hne : splitVarZ nA nB nZ k ≠ v := fun heq => by
        apply h; have := congrArg Fin.val heq; dsimp only [splitVarZ] at this; omega
      cases z k <;> simp [hne]

private theorem qLineqX_of_coeffs_eq {nA nB nZ : Nat} {l₁ l₂ : QLineq (nA + nB + nZ)}
    (h : ∀ w, l₁.coeffs w = l₂.coeffs w) (x : Assignment nA) : qLineqX l₁ x = qLineqX l₂ x :=
  qSum_congr fun i _ => by simp [h]

private theorem qLineqY_of_coeffs_eq {nA nB nZ : Nat} {l₁ l₂ : QLineq (nA + nB + nZ)}
    (h : ∀ w, l₁.coeffs w = l₂.coeffs w) (y : Assignment nB) : qLineqY l₁ y = qLineqY l₂ y :=
  qSum_congr fun j _ => by simp [h]

private theorem qLineqZ_of_coeffs_eq {nA nB nZ : Nat} {l₁ l₂ : QLineq (nA + nB + nZ)}
    (h : ∀ w, l₁.coeffs w = l₂.coeffs w) (z : Assignment nZ) : qLineqZ l₁ z = qLineqZ l₂ z :=
  qSum_congr fun k _ => by simp [h]

private theorem qLineqX_varUpper {nA nB nZ : Nat} (v : Fin (nA + nB + nZ)) (x : Assignment nA) :
    qLineqX (.varUpper v) x =
      -(if h : v.val < nA then if x ⟨v.val, h⟩ then (1 : ℚ) else 0 else 0) := by
  have hco : ∀ w, (QLineq.varUpper v).coeffs w = ((QLineq.varNonneg v).scale (-1)).coeffs w := by
    intro w; dsimp only [QLineq.varUpper, QLineq.varNonneg, QLineq.scale]; split_ifs <;> ring
  rw [qLineqX_of_coeffs_eq hco, qLineqX_scale, qLineqX_varNonneg]; ring

private theorem qLineqY_varUpper {nA nB nZ : Nat} (v : Fin (nA + nB + nZ)) (y : Assignment nB) :
    qLineqY (.varUpper v) y =
      -(if h : nA ≤ v.val ∧ v.val < nA + nB then if y ⟨v.val - nA, by omega⟩ then (1 : ℚ) else 0
        else 0) := by
  have hco : ∀ w, (QLineq.varUpper v).coeffs w = ((QLineq.varNonneg v).scale (-1)).coeffs w := by
    intro w; dsimp only [QLineq.varUpper, QLineq.varNonneg, QLineq.scale]; split_ifs <;> ring
  rw [qLineqY_of_coeffs_eq hco, qLineqY_scale, qLineqY_varNonneg]; ring

private theorem qLineqZ_varUpper {nA nB nZ : Nat} (v : Fin (nA + nB + nZ)) (z : Assignment nZ) :
    qLineqZ (.varUpper v) z =
      -(if h : nA + nB ≤ v.val then if z ⟨v.val - (nA + nB), by omega⟩ then (1 : ℚ) else 0
        else 0) := by
  have hco : ∀ w, (QLineq.varUpper v).coeffs w = ((QLineq.varNonneg v).scale (-1)).coeffs w := by
    intro w; dsimp only [QLineq.varUpper, QLineq.varNonneg, QLineq.scale]; split_ifs <;> ring
  rw [qLineqZ_of_coeffs_eq hco, qLineqZ_scale, qLineqZ_varNonneg]; ring

private theorem qLineqX_addIntLin {nA nB nZ : Nat} (l : QLineq (nA + nB + nZ))
    (π : Fin (nA + nB + nZ) → Int) (c rhsOff : ℚ) (x : Assignment nA) :
    qLineqX (l.addIntLin π c rhsOff) x =
      qLineqX l x + c * ((intSum (List.finRange nA) (fun i =>
        if x i then π (splitVarX nA nB nZ i) else 0) : Int) : ℚ) := by
  dsimp only [qLineqX, QLineq.addIntLin]
  have h1 : qSum (List.finRange nA) (fun i =>
      if x i then l.coeffs (splitVarX nA nB nZ i) + c * (π (splitVarX nA nB nZ i) : ℚ) else 0) =
      qSum (List.finRange nA) (fun i =>
        (if x i then l.coeffs (splitVarX nA nB nZ i) else 0) +
        c * (if x i then (π (splitVarX nA nB nZ i) : ℚ) else 0)) :=
    qSum_congr fun i _ => by cases x i <;> simp
  have h2 : qSum (List.finRange nA) (fun i => if x i then (π (splitVarX nA nB nZ i) : ℚ) else 0) =
      qSum (List.finRange nA) (fun i => ((if x i then π (splitVarX nA nB nZ i) else 0 : Int) : ℚ)) :=
    qSum_congr fun i _ => by cases x i <;> simp
  rw [h1, qSum_add, qSum_mul_left, h2, qSum_int_cast]

private theorem qLineqY_addIntLin {nA nB nZ : Nat} (l : QLineq (nA + nB + nZ))
    (π : Fin (nA + nB + nZ) → Int) (c rhsOff : ℚ) (y : Assignment nB) :
    qLineqY (l.addIntLin π c rhsOff) y =
      qLineqY l y + c * ((intSum (List.finRange nB) (fun j =>
        if y j then π (splitVarY nA nB nZ j) else 0) : Int) : ℚ) := by
  dsimp only [qLineqY, QLineq.addIntLin]
  have h1 : qSum (List.finRange nB) (fun j =>
      if y j then l.coeffs (splitVarY nA nB nZ j) + c * (π (splitVarY nA nB nZ j) : ℚ) else 0) =
      qSum (List.finRange nB) (fun j =>
        (if y j then l.coeffs (splitVarY nA nB nZ j) else 0) +
        c * (if y j then (π (splitVarY nA nB nZ j) : ℚ) else 0)) :=
    qSum_congr fun j _ => by cases y j <;> simp
  have h2 : qSum (List.finRange nB) (fun j => if y j then (π (splitVarY nA nB nZ j) : ℚ) else 0) =
      qSum (List.finRange nB) (fun j => ((if y j then π (splitVarY nA nB nZ j) else 0 : Int) : ℚ)) :=
    qSum_congr fun j _ => by cases y j <;> simp
  rw [h1, qSum_add, qSum_mul_left, h2, qSum_int_cast]

private theorem qLineqZ_addIntLin {nA nB nZ : Nat} (l : QLineq (nA + nB + nZ))
    (π : Fin (nA + nB + nZ) → Int) (c rhsOff : ℚ) (z : Assignment nZ) :
    qLineqZ (l.addIntLin π c rhsOff) z =
      qLineqZ l z + c * ((intSum (List.finRange nZ) (fun k =>
        if z k then π (splitVarZ nA nB nZ k) else 0) : Int) : ℚ) := by
  dsimp only [qLineqZ, QLineq.addIntLin]
  have h1 : qSum (List.finRange nZ) (fun k =>
      if z k then l.coeffs (splitVarZ nA nB nZ k) + c * (π (splitVarZ nA nB nZ k) : ℚ) else 0) =
      qSum (List.finRange nZ) (fun k =>
        (if z k then l.coeffs (splitVarZ nA nB nZ k) else 0) +
        c * (if z k then (π (splitVarZ nA nB nZ k) : ℚ) else 0)) :=
    qSum_congr fun k _ => by cases z k <;> simp
  have h2 : qSum (List.finRange nZ) (fun k => if z k then (π (splitVarZ nA nB nZ k) : ℚ) else 0) =
      qSum (List.finRange nZ) (fun k => ((if z k then π (splitVarZ nA nB nZ k) else 0 : Int) : ℚ)) :=
    qSum_congr fun k _ => by cases z k <;> simp
  rw [h1, qSum_add, qSum_mul_left, h2, qSum_int_cast]

private theorem qLineqX_addVarTerm {nA nB nZ : Nat} (l : QLineq (nA + nB + nZ))
    (v : Fin (nA + nB + nZ)) (c rhsOff : ℚ) (x : Assignment nA) :
    qLineqX (l.addVarTerm v c rhsOff) x =
      qLineqX l x + (if h : v.val < nA then if x ⟨v.val, h⟩ then c else 0 else 0) := by
  dsimp only [qLineqX, QLineq.addVarTerm]
  have h1 : qSum (List.finRange nA) (fun i =>
      if x i then l.coeffs (splitVarX nA nB nZ i) + (if splitVarX nA nB nZ i = v then c else 0)
      else 0) =
      qSum (List.finRange nA) (fun i =>
        (if x i then l.coeffs (splitVarX nA nB nZ i) else 0) +
        (if splitVarX nA nB nZ i = v then (if x i then c else 0) else 0)) :=
    qSum_congr fun i _ => by cases x i <;> split_ifs <;> ring
  rw [h1, qSum_add]
  congr 1
  by_cases h : v.val < nA
  · simp only [h, ↓reduceDIte]
    have h2 : qSum (List.finRange nA) (fun i => if splitVarX nA nB nZ i = v then
        (if x i then c else 0) else 0) =
        qSum (List.finRange nA) (fun i => if i = ⟨v.val, h⟩ then
          (if x ⟨v.val, h⟩ then c else 0) else 0) :=
      qSum_congr fun i _ => by
        by_cases hi : i = ⟨v.val, h⟩
        · subst hi; simp [show splitVarX nA nB nZ ⟨v.val, h⟩ = v from Fin.ext rfl]
        · have hne : splitVarX nA nB nZ i ≠ v := fun heq => by
            apply hi; apply Fin.ext; change i.val = v.val; exact congrArg Fin.val heq
          simp [hi, hne]
    rw [h2, qSum_ite_eq_of_nodup (List.nodup_finRange nA) (List.mem_finRange _)]
  · simp only [h, ↓reduceDIte]
    exact qSum_zero_of_all fun i _ => by
      have hne : splitVarX nA nB nZ i ≠ v := fun heq => h (heq ▸ i.isLt)
      simp [hne]

private theorem qLineqY_addVarTerm {nA nB nZ : Nat} (l : QLineq (nA + nB + nZ))
    (v : Fin (nA + nB + nZ)) (c rhsOff : ℚ) (y : Assignment nB) :
    qLineqY (l.addVarTerm v c rhsOff) y =
      qLineqY l y + (if h : nA ≤ v.val ∧ v.val < nA + nB then
        if y ⟨v.val - nA, by omega⟩ then c else 0 else 0) := by
  dsimp only [qLineqY, QLineq.addVarTerm]
  have h1 : qSum (List.finRange nB) (fun j =>
      if y j then l.coeffs (splitVarY nA nB nZ j) + (if splitVarY nA nB nZ j = v then c else 0)
      else 0) =
      qSum (List.finRange nB) (fun j =>
        (if y j then l.coeffs (splitVarY nA nB nZ j) else 0) +
        (if splitVarY nA nB nZ j = v then (if y j then c else 0) else 0)) :=
    qSum_congr fun j _ => by cases y j <;> split_ifs <;> ring
  rw [h1, qSum_add]
  congr 1
  by_cases h : nA ≤ v.val ∧ v.val < nA + nB
  · have h2 : qSum (List.finRange nB) (fun j => if splitVarY nA nB nZ j = v then
        (if y j then c else 0) else 0) =
        qSum (List.finRange nB) (fun j => if j = ⟨v.val - nA, by omega⟩ then
          (if y ⟨v.val - nA, by omega⟩ then c else 0) else 0) :=
      qSum_congr fun j _ => by
        by_cases hj : j = ⟨v.val - nA, by omega⟩
        · subst hj
          simp [show splitVarY nA nB nZ ⟨v.val - nA, by omega⟩ = v by
            apply Fin.ext; dsimp only [splitVarY]; omega]
        · have hne : splitVarY nA nB nZ j ≠ v := fun heq => by
            apply hj; apply Fin.ext; change j.val = v.val - nA
            have hval := congrArg Fin.val heq; dsimp only [splitVarY] at hval; omega
          simp [hj, hne]
    rw [h2, qSum_ite_eq_of_nodup (List.nodup_finRange nB) (List.mem_finRange _)]
    simp [h]
  · simp only [h, ↓reduceDIte]
    exact qSum_zero_of_all fun j _ => by
      have hne : splitVarY nA nB nZ j ≠ v := fun heq => by
        apply h; have := congrArg Fin.val heq; dsimp only [splitVarY] at this; omega
      simp [hne]

private theorem qLineqZ_addVarTerm {nA nB nZ : Nat} (l : QLineq (nA + nB + nZ))
    (v : Fin (nA + nB + nZ)) (c rhsOff : ℚ) (z : Assignment nZ) :
    qLineqZ (l.addVarTerm v c rhsOff) z =
      qLineqZ l z + (if h : nA + nB ≤ v.val then
        if z ⟨v.val - (nA + nB), by omega⟩ then c else 0 else 0) := by
  dsimp only [qLineqZ, QLineq.addVarTerm]
  have h1 : qSum (List.finRange nZ) (fun k =>
      if z k then l.coeffs (splitVarZ nA nB nZ k) + (if splitVarZ nA nB nZ k = v then c else 0)
      else 0) =
      qSum (List.finRange nZ) (fun k =>
        (if z k then l.coeffs (splitVarZ nA nB nZ k) else 0) +
        (if splitVarZ nA nB nZ k = v then (if z k then c else 0) else 0)) :=
    qSum_congr fun k _ => by cases z k <;> split_ifs <;> ring
  rw [h1, qSum_add]
  congr 1
  by_cases h : nA + nB ≤ v.val
  · simp only [h, ↓reduceDIte]
    have h2 : qSum (List.finRange nZ) (fun k => if splitVarZ nA nB nZ k = v then
        (if z k then c else 0) else 0) =
        qSum (List.finRange nZ) (fun k => if k = ⟨v.val - (nA + nB), by omega⟩ then
          (if z ⟨v.val - (nA + nB), by omega⟩ then c else 0) else 0) :=
      qSum_congr fun k _ => by
        by_cases hk : k = ⟨v.val - (nA + nB), by omega⟩
        · subst hk
          simp [show splitVarZ nA nB nZ ⟨v.val - (nA + nB), by omega⟩ = v by
            apply Fin.ext; dsimp only [splitVarZ]; omega]
        · have hne : splitVarZ nA nB nZ k ≠ v := fun heq => by
            apply hk; apply Fin.ext; change k.val = v.val - (nA + nB)
            have hval := congrArg Fin.val heq; dsimp only [splitVarZ] at hval; omega
          simp [hk, hne]
    rw [h2, qSum_ite_eq_of_nodup (List.nodup_finRange nZ) (List.mem_finRange _)]
  · simp only [h, ↓reduceDIte]
    exact qSum_zero_of_all fun k _ => by
      have hne : splitVarZ nA nB nZ k ≠ v := fun heq => by
        apply h; have := congrArg Fin.val heq; dsimp only [splitVarZ] at this; omega
      simp [hne]

private theorem qLineqX_cgDiv_eq {nA nB nZ d : Nat} {l : QLineq (nA + nB + nZ)}
    (hm : l.isIntMultiple d = true) (x : Assignment nA) :
    qLineqX (l.cgDiv d) x = qLineqX l x / (d : ℚ) := by
  dsimp only [QLineq.isIntMultiple] at hm
  rw [Bool.and_eq_true, List.all_eq_true] at hm
  have hdiv : ∀ v : Fin (nA + nB + nZ),
      ((⌊l.coeffs v / (d : ℚ)⌋ : Int) : ℚ) = l.coeffs v / (d : ℚ) := fun v =>
    decide_eq_true_eq.mp (hm.2 v (List.mem_finRange v))
  dsimp only [qLineqX, QLineq.cgDiv]
  have hcon : qSum (List.finRange nA) (fun i =>
      if x i then ((⌊l.coeffs (splitVarX nA nB nZ i) / (d : ℚ)⌋ : Int) : ℚ) else 0) =
      qSum (List.finRange nA) (fun i =>
        (1 / (d : ℚ)) * (if x i then l.coeffs (splitVarX nA nB nZ i) else 0)) := by
    refine qSum_congr fun i _ => ?_
    rw [hdiv (splitVarX nA nB nZ i)]; cases x i <;> simp [div_eq_mul_inv, mul_comm]
  rw [hcon, qSum_mul_left]; ring

private theorem qLineqY_cgDiv_eq {nA nB nZ d : Nat} {l : QLineq (nA + nB + nZ)}
    (hm : l.isIntMultiple d = true) (y : Assignment nB) :
    qLineqY (l.cgDiv d) y = qLineqY l y / (d : ℚ) := by
  dsimp only [QLineq.isIntMultiple] at hm
  rw [Bool.and_eq_true, List.all_eq_true] at hm
  have hdiv : ∀ v : Fin (nA + nB + nZ),
      ((⌊l.coeffs v / (d : ℚ)⌋ : Int) : ℚ) = l.coeffs v / (d : ℚ) := fun v =>
    decide_eq_true_eq.mp (hm.2 v (List.mem_finRange v))
  dsimp only [qLineqY, QLineq.cgDiv]
  have hcon : qSum (List.finRange nB) (fun j =>
      if y j then ((⌊l.coeffs (splitVarY nA nB nZ j) / (d : ℚ)⌋ : Int) : ℚ) else 0) =
      qSum (List.finRange nB) (fun j =>
        (1 / (d : ℚ)) * (if y j then l.coeffs (splitVarY nA nB nZ j) else 0)) := by
    refine qSum_congr fun j _ => ?_
    rw [hdiv (splitVarY nA nB nZ j)]; cases y j <;> simp [div_eq_mul_inv, mul_comm]
  rw [hcon, qSum_mul_left]; ring

private theorem qLineqZ_cgDiv_eq {nA nB nZ d : Nat} {l : QLineq (nA + nB + nZ)}
    (hm : l.isIntMultiple d = true) (z : Assignment nZ) :
    qLineqZ (l.cgDiv d) z = qLineqZ l z / (d : ℚ) := by
  dsimp only [QLineq.isIntMultiple] at hm
  rw [Bool.and_eq_true, List.all_eq_true] at hm
  have hdiv : ∀ v : Fin (nA + nB + nZ),
      ((⌊l.coeffs v / (d : ℚ)⌋ : Int) : ℚ) = l.coeffs v / (d : ℚ) := fun v =>
    decide_eq_true_eq.mp (hm.2 v (List.mem_finRange v))
  dsimp only [qLineqZ, QLineq.cgDiv]
  have hcon : qSum (List.finRange nZ) (fun k =>
      if z k then ((⌊l.coeffs (splitVarZ nA nB nZ k) / (d : ℚ)⌋ : Int) : ℚ) else 0) =
      qSum (List.finRange nZ) (fun k =>
        (1 / (d : ℚ)) * (if z k then l.coeffs (splitVarZ nA nB nZ k) else 0)) := by
    refine qSum_congr fun k _ => ?_
    rw [hdiv (splitVarZ nA nB nZ k)]; cases z k <;> simp [div_eq_mul_inv, mul_comm]
  rw [hcon, qSum_mul_left]; ring

private theorem qLineqX_cgDiv_isInt {nA nB nZ d : Nat} (l : QLineq (nA + nB + nZ))
    (x : Assignment nA) : ∃ m : Int, qLineqX (l.cgDiv d) x = (m : ℚ) := by
  refine ⟨intSum (List.finRange nA) (fun i =>
    if x i then ⌊l.coeffs (splitVarX nA nB nZ i) / (d : ℚ)⌋ else 0), ?_⟩
  dsimp only [qLineqX, QLineq.cgDiv]
  rw [← qSum_int_cast]
  exact qSum_congr fun i _ => by cases x i <;> simp

private theorem qLineqY_cgDiv_isInt {nA nB nZ d : Nat} (l : QLineq (nA + nB + nZ))
    (y : Assignment nB) : ∃ m : Int, qLineqY (l.cgDiv d) y = (m : ℚ) := by
  refine ⟨intSum (List.finRange nB) (fun j =>
    if y j then ⌊l.coeffs (splitVarY nA nB nZ j) / (d : ℚ)⌋ else 0), ?_⟩
  dsimp only [qLineqY, QLineq.cgDiv]
  rw [← qSum_int_cast]
  exact qSum_congr fun j _ => by cases y j <;> simp

private theorem qLineqZ_cgDiv_isInt {nA nB nZ d : Nat} (l : QLineq (nA + nB + nZ))
    (z : Assignment nZ) : ∃ m : Int, qLineqZ (l.cgDiv d) z = (m : ℚ) := by
  refine ⟨intSum (List.finRange nZ) (fun k =>
    if z k then ⌊l.coeffs (splitVarZ nA nB nZ k) / (d : ℚ)⌋ else 0), ?_⟩
  dsimp only [qLineqZ, QLineq.cgDiv]
  rw [← qSum_int_cast]
  exact qSum_congr fun k _ => by cases z k <;> simp

private theorem qLineqY_ofClause_of_isAClause {nA nB nZ : Nat} {c : Clause (nA + nB + nZ)}
    (hc : isAClause nA nB nZ c = true) (y : Assignment nB) :
    qLineqY (QLineq.ofClause c) y = 0 := by
  have hcA : ∀ l ∈ c, isVarY nA nB nZ l.var = false := fun l hl => by
    have := (List.all_eq_true.mp hc) l hl
    simpa [Bool.not_eq_true'] using this
  refine qLineqY_of_not_varY _ (fun j => ?_) y
  dsimp only [QLineq.ofClause, QLineq.ofCPLineq, clauseToCPLineq]
  have hzero : intSum c (fun l =>
      if l.var == splitVarY nA nB nZ j then (if l.sign then 1 else -1) else 0) = 0 := by
    refine intSum_zero_of_all fun l hl => ?_
    have hne : l.var ≠ splitVarY nA nB nZ j := by
      intro heq
      have h1 := hcA l hl; rw [heq] at h1
      dsimp only [isVarY, splitVarY] at h1
      have hlt : nA + j.val < nA + nB := by omega
      simp [hlt] at h1
    simp [beq_false_of_ne hne]
  rw [hzero]; rfl

private theorem qLineqX_ofClause_of_isBClause {nA nB nZ : Nat} {c : Clause (nA + nB + nZ)}
    (hc : isBClause nA nB nZ c = true) (x : Assignment nA) :
    qLineqX (QLineq.ofClause c) x = 0 := by
  have hcB : ∀ l ∈ c, isVarX nA nB nZ l.var = false := fun l hl => by
    have := (List.all_eq_true.mp hc) l hl
    simpa [Bool.not_eq_true'] using this
  refine qLineqX_of_not_varX _ (fun i => ?_) x
  dsimp only [QLineq.ofClause, QLineq.ofCPLineq, clauseToCPLineq]
  have hzero : intSum c (fun l =>
      if l.var == splitVarX nA nB nZ i then (if l.sign then 1 else -1) else 0) = 0 := by
    refine intSum_zero_of_all fun l hl => ?_
    have hne : l.var ≠ splitVarX nA nB nZ i := by
      intro heq
      have h1 := hcB l hl; rw [heq] at h1
      dsimp only [isVarX, splitVarX] at h1
      simp [i.isLt] at h1
    simp [beq_false_of_ne hne]
  rw [hzero]; rfl

private theorem qLineqZ_ofClause_posZ {nA nB nZ : Nat} (c : Clause (nA + nB + nZ))
    (hpos : ∀ l ∈ c, isVarZ nA nB nZ l.var = true → l.sign = true)
    (z : Assignment nZ) :
    qLineqZ (QLineq.ofClause c) z =
      qSum (zVarsOfClause (nA := nA) (nB := nB) (nZ := nZ) c) (fun k => boolToRat (z k)) := by
  dsimp only [qLineqZ, QLineq.ofClause, QLineq.ofCPLineq, clauseToCPLineq]
  induction c with
  | nil =>
      simp only [zVarsOfClause, qSum_nil]
      exact qSum_zero_of_all fun k _ => by cases z k <;> simp [intSum_nil]
  | cons lt ls ih =>
      have hls : ∀ l ∈ ls, isVarZ nA nB nZ l.var = true → l.sign = true := fun l hl =>
        hpos l (List.mem_cons_of_mem _ hl)
      have ih' := ih hls
      have hstep : qSum (List.finRange nZ) (fun k =>
          if z k then ((intSum (lt :: ls) (fun l =>
            if l.var == splitVarZ nA nB nZ k then (if l.sign then 1 else -1) else 0) : Int) : ℚ)
          else 0) =
          qSum (List.finRange nZ) (fun k =>
            (if z k then ((intSum ls (fun l =>
              if l.var == splitVarZ nA nB nZ k then (if l.sign then 1 else -1) else 0) : Int) : ℚ)
            else 0) +
            (if nA + nB ≤ lt.var.val then
              (if splitVarZ nA nB nZ k = lt.var then boolToRat (z k) else 0)
            else 0)) := by
        refine qSum_congr fun k _ => ?_
        rw [intSum_cons]
        by_cases hZ : nA + nB ≤ lt.var.val
        · have hs : lt.sign = true :=
            hpos lt List.mem_cons_self (by dsimp only [isVarZ]; exact decide_eq_true hZ)
          simp only [hZ, ↓reduceIte, hs]
          by_cases hk : splitVarZ nA nB nZ k = lt.var
          · cases z k <;> simp [hk, boolToRat]
            ring
          · have hbeq : (lt.var == splitVarZ nA nB nZ k) = false :=
              beq_false_of_ne (fun e => hk e.symm)
            simp only [hk, hbeq, ↓reduceIte]; cases z k <;> simp
        · have hne : splitVarZ nA nB nZ k ≠ lt.var := fun e => by
            apply hZ; have := congrArg Fin.val e; dsimp only [splitVarZ] at this; omega
          have hbeq : (lt.var == splitVarZ nA nB nZ k) = false :=
              beq_false_of_ne (fun e => hne e.symm)
          simp only [hZ, ↓reduceIte, hbeq]; cases z k <;> simp
      rw [hstep, qSum_add, ih']
      dsimp only [zVarsOfClause]
      by_cases hZ : nA + nB ≤ lt.var.val
      · simp only [hZ, ↓reduceIte, ↓reduceDIte, qSum_cons]
        let k₀ : Fin nZ := ⟨lt.var.val - (nA + nB), by omega⟩
        have hkeq : splitVarZ nA nB nZ k₀ = lt.var := by
          apply Fin.ext; dsimp only [splitVarZ, k₀]; omega
        have hsingle : qSum (List.finRange nZ) (fun k =>
            if splitVarZ nA nB nZ k = lt.var then boolToRat (z k) else 0) =
            boolToRat (z k₀) := by
          have hcon : qSum (List.finRange nZ) (fun k =>
              if splitVarZ nA nB nZ k = lt.var then boolToRat (z k) else 0) =
              qSum (List.finRange nZ) (fun k => if k = k₀ then boolToRat (z k₀) else 0) :=
            qSum_congr fun k _ => by
              by_cases hk : k = k₀
              · subst hk; simp [hkeq]
              · have hne : splitVarZ nA nB nZ k ≠ lt.var := fun e => by
                  apply hk; apply Fin.ext; change k.val = lt.var.val - (nA + nB)
                  have hval := congrArg Fin.val (e.trans hkeq.symm); dsimp only [splitVarZ] at hval; omega
                simp [hk, hne]
          rw [hcon, qSum_ite_eq_of_nodup (List.nodup_finRange nZ) (List.mem_finRange k₀)]
        rw [hsingle]; ring
      · simp only [hZ, ↓reduceIte, ↓reduceDIte]
        have hz0 : qSum (List.finRange nZ) (fun _ => (0 : ℚ)) = 0 := qSum_zero_of_all fun _ _ => rfl
        rw [hz0, add_zero]

/-! ## Section 2: Pudlák (1999) & Dash (2002 / 2005) Split-Local `LS₀` + Split-Cut Interpolation -/

/-- Integer coefficient vector `π` is supported strictly on private `A`-variables (`< nA`). -/
def IntVecLocalX {nA nB nZ : Nat} (π : Fin (nA + nB + nZ) → Int) : Prop :=
  ∀ w : Fin (nA + nB + nZ), nA ≤ w.val → π w = 0

/-- Integer coefficient vector `π` is supported strictly on private `B`-variables
(`[nA, nA + nB)`). -/
def IntVecLocalY {nA nB nZ : Nat} (π : Fin (nA + nB + nZ) → Int) : Prop :=
  ∀ w : Fin (nA + nB + nZ), w.val < nA ∨ nA + nB ≤ w.val → π w = 0

/-- Decidable Boolean check for `IntVecLocalX π`. -/
def isIntVecLocalXBool {nA nB nZ : Nat} (π : Fin (nA + nB + nZ) → Int) : Bool :=
  (List.finRange (nA + nB + nZ)).all fun w =>
    if nA ≤ w.val then decide (π w = 0) else true

private theorem isIntVecLocalXBool_iff {nA nB nZ : Nat} {π : Fin (nA + nB + nZ) → Int} :
    isIntVecLocalXBool π = true ↔ IntVecLocalX π := by
  dsimp only [isIntVecLocalXBool, IntVecLocalX]
  rw [List.all_eq_true]
  constructor
  · intro h w hw
    have hw' := h w (List.mem_finRange w)
    simpa [hw] using hw'
  · intro h w _
    by_cases hw : nA ≤ w.val
    · simpa [hw] using h w hw
    · simp [hw]

/-- Split-locality predicate for `LS0SplitDAGStep` (Pudlák 1999; Dash 2002 / 2005 *MOR*):
every `add`, `scale`, `cgDiv`, axiom, and single-variable `branchVar` step (on `X`, `Y`, or
shared `Z` variables) is completely unrestricted, while general multi-variable `splitCut`
disjunctions act strictly within the private `A`-block `X` or the private `B`-block `Y`. -/
def IsSplitLocalStep (nA nB nZ : Nat) : LS0SplitDAGStep (nA + nB + nZ) → Prop
  | .splitCut π _ _ _ _ _ _ => IntVecLocalX π ∨ IntVecLocalY π
  | _ => True

/-- Proof-level split-locality predicate for `LS0SplitDAGProof S.toCNF`. -/
def IsSplitLocalProof {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (π : LS0SplitDAGProof S.toCNF) : Prop :=
  ∀ s ∈ π.steps, IsSplitLocalStep nA nB nZ s

/-- Every unrestricted `PureLS0DAGProof S.toCNF` (arbitrary `branchVar` over `X`, `Y`, and `Z`)
is automatically split-local. -/
theorem pureLS0DAG_isSplitLocal {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (π : PureLS0DAGProof S.toCNF) :
    IsSplitLocalProof S π.toLS0SplitDAGProof := fun s hs => by
  have hp := List.all_eq_true.mp π.pure_ls0 s hs
  cases s with
  | splitCut _ _ _ _ _ _ _ => simp [LS0SplitDAGStep.isPureLS0] at hp
  | _ => trivial

/-- Constructive monotone gate compiler accumulating `∑_{k ∈ zs} z_k` onto wire `w0`. -/
def buildQZSumGates {nZ : Nat} (gs : List (MRCGate nZ)) (w0 : MRCWire nZ) :
    List (Fin nZ) → List (MRCGate nZ) × MRCWire nZ
  | [] => (gs, w0)
  | k :: ks =>
      let g : MRCGate nZ := .binary (· + ·) add_mono_rat_local w0 (.var k)
      buildQZSumGates (gs ++ [g]) (.gate gs.length) ks

private theorem buildQZSumGates_spec {nZ : Nat} (zs : List (Fin nZ)) :
    ∀ (gs : List (MRCGate nZ)) (w0 : MRCWire nZ) (base : Assignment nZ → ℚ),
      w0.valid gs.length = true →
      (∀ (i : Nat) (hi : i < gs.length), gs[i].valid i = true) →
      (∀ z : Assignment nZ, w0.eval z (evalMRCGates z gs []) = base z) →
      let res := buildQZSumGates gs w0 zs
      (∃ extra : List (MRCGate nZ), res.1 = gs ++ extra ∧ extra.length = zs.length) ∧
      res.2.valid res.1.length = true ∧
      (∀ (i : Nat) (hi : i < res.1.length), res.1[i].valid i = true) ∧
      (∀ z : Assignment nZ,
        res.2.eval z (evalMRCGates z res.1 []) =
          base z + qSum zs (fun k => boolToRat (z k))) := by
  induction zs with
  | nil =>
      intro gs w0 base hw0 hgs hev
      refine ⟨⟨[], by simp [buildQZSumGates], rfl⟩, hw0, hgs, fun z => ?_⟩
      change w0.eval z (evalMRCGates z gs []) = base z + qSum [] _
      rw [hev z, qSum_nil, add_zero]
  | cons k ks ih =>
      intro gs w0 base hw0 hgs hev
      let g : MRCGate nZ := .binary (· + ·) add_mono_rat_local w0 (.var k)
      have hg_val : g.valid gs.length = true := by
        dsimp only [g, MRCGate.valid]; rw [hw0]; rfl
      let gs1 := gs ++ [g]
      have hgs' : ∀ (i : Nat) (hi : i < gs1.length), gs1[i].valid i = true := by
        intro i hi
        dsimp only [gs1] at hi ⊢
        rw [List.length_append, List.length_singleton] at hi
        by_cases hlt : i < gs.length
        · rw [List.getElem_append_left hlt]; exact hgs i hlt
        · have heq : i = gs.length := by omega
          subst heq; simp [hg_val]
      have hw'_val : (MRCWire.gate gs.length : MRCWire nZ).valid gs1.length = true := by
        simp [gs1, MRCWire.valid]
      have hw'_ev : ∀ z : Assignment nZ,
          (MRCWire.gate gs.length : MRCWire nZ).eval z (evalMRCGates z gs1 []) =
            base z + boolToRat (z k) := fun z => by
        dsimp only [gs1, MRCWire.eval]
        rw [evalMRCGates_snoc_getD]
        dsimp only [g, MRCGate.eval]
        rw [hev z]; rfl
      have hrec := ih gs1 (.gate gs.length) (fun z => base z + boolToRat (z k))
        hw'_val hgs' hw'_ev
      rcases hrec with ⟨⟨extra, hex, hex_len⟩, hw_out, hgs_out, hev_out⟩
      refine ⟨⟨g :: extra, ?_, ?_⟩, hw_out, hgs_out, fun z => ?_⟩
      · dsimp only [buildQZSumGates]
        rw [hex]; simp [gs1, List.append_assoc]
      · simp [hex_len]
      · dsimp only [buildQZSumGates]
        rw [hev_out z, qSum_cons]; ring

/-- Encode clause `c ∈ S.clausesA` as a monotone real sub-circuit computing
`qLineqZ (QLineq.ofClause c) z - (QLineq.ofClause c).rhs` with at most
`(zVarsOfClause c).length` gates. -/
def compileAClauseGates {nA nB nZ : Nat} (gs : List (MRCGate nZ))
    (c : Clause (nA + nB + nZ)) : List (MRCGate nZ) × MRCWire nZ :=
  let rhs : ℚ := (QLineq.ofClause c).rhs
  match zVarsOfClause (nA := nA) (nB := nB) (nZ := nZ) c with
  | [] => (gs, .const (-rhs))
  | k :: ks =>
      let res := buildQZSumGates gs (.var k) ks
      let g : MRCGate nZ := .unary (fun a => a - rhs) (fun _ _ h => sub_le_sub_right h rhs) res.2
      (res.1 ++ [g], .gate res.1.length)

private theorem compileAClauseGates_spec {nA nB nZ : Nat}
    (gs : List (MRCGate nZ)) (c : Clause (nA + nB + nZ))
    (hgs : ∀ (i : Nat) (hi : i < gs.length), gs[i].valid i = true)
    (hpos : ∀ l ∈ c, isVarZ nA nB nZ l.var = true → l.sign = true) :
    let res := compileAClauseGates (nA := nA) (nB := nB) (nZ := nZ) gs c
    (∃ extra : List (MRCGate nZ), res.1 = gs ++ extra ∧
      extra.length ≤ (zVarsOfClause (nA := nA) (nB := nB) (nZ := nZ) c).length) ∧
    res.2.valid res.1.length = true ∧
    (∀ (i : Nat) (hi : i < res.1.length), res.1[i].valid i = true) ∧
    (∀ z : Assignment nZ,
      res.2.eval z (evalMRCGates z res.1 []) =
        qLineqZ (QLineq.ofClause c) z - (QLineq.ofClause c).rhs) := by
  dsimp only [compileAClauseGates]
  cases hz : zVarsOfClause (nA := nA) (nB := nB) (nZ := nZ) c with
  | nil =>
      refine ⟨⟨[], by simp, by simp⟩, rfl, hgs, fun z => ?_⟩
      rw [qLineqZ_ofClause_posZ c hpos z, hz, qSum_nil]
      simp [MRCWire.eval]
  | cons k ks =>
      have hw0_val : (MRCWire.var k : MRCWire nZ).valid gs.length = true := rfl
      have hw0_ev : ∀ z : Assignment nZ,
          (MRCWire.var k : MRCWire nZ).eval z (evalMRCGates z gs []) = boolToRat (z k) :=
        fun _ => rfl
      have hbz := buildQZSumGates_spec ks gs (.var k) (fun z => boolToRat (z k))
        hw0_val hgs hw0_ev
      rcases hbz with ⟨⟨extra, hex, hex_len⟩, hres2_val, hres1_val, hres_ev⟩
      let res := buildQZSumGates gs (.var k) ks
      let rhs : ℚ := (QLineq.ofClause c).rhs
      let g : MRCGate nZ := .unary (fun a => a - rhs) (fun _ _ h => sub_le_sub_right h rhs) res.2
      have hg_val : g.valid res.1.length = true := hres2_val
      let gs1 := res.1 ++ [g]
      have hgs' : ∀ (i : Nat) (hi : i < gs1.length), gs1[i].valid i = true := by
        intro i hi
        dsimp only [gs1] at hi ⊢
        rw [List.length_append, List.length_singleton] at hi
        by_cases hlt : i < res.1.length
        · rw [List.getElem_append_left hlt]; exact hres1_val i hlt
        · have heq : i = res.1.length := by omega
          subst heq; simp [hg_val]
      refine ⟨⟨extra ++ [g], ?_, ?_⟩, ?_, hgs', fun z => ?_⟩
      · change res.1 ++ [g] = gs ++ (extra ++ [g])
        rw [hex, List.append_assoc]
      · simp [hex_len]
      · simp [MRCWire.valid]
      · dsimp only [MRCWire.eval]
        rw [evalMRCGates_snoc_getD]
        dsimp only [g, MRCGate.eval]
        rw [hres_ev z, qLineqZ_ofClause_posZ c hpos z, hz, qSum_cons]

/-- Monotone real-circuit step compiler for split-local `LS0SplitDAGStep`. -/
def ls0SplitInterpStep {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (st : List (MRCGate nZ) × List (MRCWire nZ))
    (s : LS0SplitDAGStep (nA + nB + nZ)) : List (MRCGate nZ) × List (MRCWire nZ) :=
  let gs := st.1
  let ws := st.2
  match s with
  | .axiomClause c =>
      if c ∈ S.clausesA then
        let res := compileAClauseGates (nA := nA) (nB := nB) (nZ := nZ) gs c
        (res.1, ws ++ [res.2])
      else
        (gs, ws ++ [.const 0])
  | .axiomNonneg v =>
      if hZ : nA + nB ≤ v.val then
        (gs, ws ++ [.var ⟨v.val - (nA + nB), by omega⟩])
      else
        (gs, ws ++ [.const 0])
  | .axiomUpper v =>
      if v.val < nA then (gs, ws ++ [.const 1]) else (gs, ws ++ [.const 0])
  | .axiomOne => (gs, ws ++ [.const 0])
  | .add i j =>
      let g : MRCGate nZ := .binary (· + ·) add_mono_rat_local
        (ws.getD i (.const 0)) (ws.getD j (.const 0))
      (gs ++ [g], ws ++ [.gate gs.length])
  | .scale c i =>
      let g : MRCGate nZ := .unary (fun r => max 0 c * r)
        (fun _ _ h => mul_le_mul_of_nonneg_left h (le_max_left 0 c)) (ws.getD i (.const 0))
      (gs ++ [g], ws ++ [.gate gs.length])
  | .cgDiv d i =>
      let dQ : ℚ := max 1 (d : ℚ)
      let g : MRCGate nZ := .unary (fun r => ((⌊r / dQ⌋ : Int) : ℚ))
        (fun _ _ h => floor_div_mono_rat_local (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)) _ _ h)
        (ws.getD i (.const 0))
      (gs ++ [g], ws ++ [.gate gs.length])
  | .branchVar v i₀ i₁ _ β _ =>
      let w₀ := ws.getD i₀ (.const 0)
      let w₁ := ws.getD i₁ (.const 0)
      if v.val < nA then
        let g : MRCGate nZ := .binary (fun a b => max a (b - β))
          (fun _ _ _ _ ha hb => max_le_max ha (sub_le_sub_right hb β)) w₀ w₁
        (gs ++ [g], ws ++ [.gate gs.length])
      else if hY : v.val < nA + nB then
        let g : MRCGate nZ := .binary min (fun _ _ _ _ ha hb => min_le_min ha hb) w₀ w₁
        (gs ++ [g], ws ++ [.gate gs.length])
      else
        let k : Fin nZ := ⟨v.val - (nA + nB), by have := v.isLt; omega⟩
        let vmax : ℚ := w₁.eval (fun _ => true) (evalMRCGates (fun _ => true) gs [])
        let g₁ : MRCGate nZ := .binary (fun a r => if r ≤ 0 then a else max a vmax)
          (fun a₁ a₂ b₁ b₂ ha hb => by
            by_cases h1 : b₁ ≤ 0 <;> by_cases h2 : b₂ ≤ 0
            · simp only [h1, h2, ↓reduceIte]; exact ha
            · simp only [h1, h2, ↓reduceIte]; exact le_trans ha (le_max_left _ _)
            · linarith
            · simp only [h1, h2, ↓reduceIte]; exact max_le_max ha (le_refl vmax))
          w₀ (.var k)
        let g₂ : MRCGate nZ := .binary min (fun _ _ _ _ ha hb => min_le_min ha hb)
          (.gate gs.length) w₁
        (gs ++ [g₁, g₂], ws ++ [.gate (gs.length + 1)])
  | .splitCut π π₀ i₀ i₁ α β _ =>
      let w₀ := ws.getD i₀ (.const 0)
      let w₁ := ws.getD i₁ (.const 0)
      if isIntVecLocalXBool π then
        let c₀ : ℚ := α * (π₀ : ℚ)
        let c₁ : ℚ := β * ((π₀ + 1 : Int) : ℚ)
        let g : MRCGate nZ := .binary (fun a b => max (a + c₀) (b - c₁))
          (fun _ _ _ _ ha hb => max_le_max (by linarith) (sub_le_sub_right hb c₁)) w₀ w₁
        (gs ++ [g], ws ++ [.gate gs.length])
      else
        let g : MRCGate nZ := .binary min (fun _ _ _ _ ha hb => min_le_min ha hb) w₀ w₁
        (gs ++ [g], ws ++ [.gate gs.length])

/-- Sequential fold executing `ls0SplitInterpStep` across `LS0SplitDAGStep`s. -/
def ls0SplitInterpRun {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (st : List (MRCGate nZ) × List (MRCWire nZ)) :
    List (LS0SplitDAGStep (nA + nB + nZ)) → List (MRCGate nZ) × List (MRCWire nZ)
  | [] => st
  | s :: ss => ls0SplitInterpRun S (ls0SplitInterpStep S st s) ss

/-- Extract a monotone real circuit interpolant `MonotoneRealCircuit nZ` from any
split-local `LS0SplitDAGProof S.toCNF`. -/
def extractLS0SplitRealInterpolant {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (π : LS0SplitDAGProof S.toCNF) : MonotoneRealCircuit nZ :=
  let st := ls0SplitInterpRun S ([], []) π.steps
  let lines := ls0SplitRun [] π.steps
  let lastLine := lines.getD (π.steps.length - 1) (.zero (nA + nB + nZ))
  let lastWire := st.2.getD (π.steps.length - 1) (.const 0)
  let slope : ℚ := if 0 < lastLine.rhs then 1 / lastLine.rhs else 0
  let hslope : 0 ≤ slope := by
    dsimp only [slope]
    split_ifs with h
    · exact div_nonneg zero_le_one (le_of_lt h)
    · exact le_refl 0
  let gFinal : MRCGate nZ := .unary (fun r => slope * (r + lastLine.rhs))
    (fun _ _ h => mul_le_mul_of_nonneg_left (by linarith) hslope)
    lastWire
  { gates := st.1 ++ [gFinal], output := .gate st.1.length }

/-- Semantic `B`-side balance value `M_t(z)` associated with a single `LS0SplitDAGStep`. -/
def ls0SplitMStep {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) (z : Assignment nZ)
    (prevM : List ℚ) (s : LS0SplitDAGStep (nA + nB + nZ)) : ℚ :=
  match s with
  | .axiomClause c =>
      if c ∈ S.clausesA then 0
      else (QLineq.ofClause c).rhs - qLineqZ (QLineq.ofClause c) z
  | .axiomNonneg _ => 0
  | .axiomUpper v =>
      if _h1 : v.val < nA then 0
      else if _h2 : v.val < nA + nB then -1
      else boolToRat (z ⟨v.val - (nA + nB), by omega⟩) - 1
  | .axiomOne => -1
  | .add i j => prevM.getD i 0 + prevM.getD j 0
  | .scale c i => c * prevM.getD i 0
  | .cgDiv d i => ((⌈prevM.getD i 0 / (d : ℚ)⌉ : Int) : ℚ)
  | .branchVar v i₀ i₁ _ β _ =>
      let m₀ := prevM.getD i₀ 0
      let m₁ := prevM.getD i₁ 0
      if v.val < nA then max m₀ m₁
      else if hY : v.val < nA + nB then min m₀ (m₁ + β)
      else if z ⟨v.val - (nA + nB), by have := v.isLt; omega⟩ = false then m₀ else m₁
  | .splitCut π π₀ i₀ i₁ α β _ =>
      let m₀ := prevM.getD i₀ 0
      let m₁ := prevM.getD i₁ 0
      if isIntVecLocalXBool π then max m₀ m₁
      else min (m₀ - α * (π₀ : ℚ)) (m₁ + β * ((π₀ + 1 : Int) : ℚ))

/-- Sequential evaluation of `M_t(z)` across `LS0SplitDAGStep`s. -/
def ls0SplitMRun {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) (z : Assignment nZ)
    (prevM : List ℚ) : List (LS0SplitDAGStep (nA + nB + nZ)) → List ℚ
  | [] => prevM
  | s :: ss => ls0SplitMRun S z (prevM ++ [ls0SplitMStep S z prevM s]) ss

private theorem intVecLocalX_yz_zero {nA nB nZ : Nat} {π : Fin (nA + nB + nZ) → Int}
    (hX : IntVecLocalX π) :
    (∀ j : Fin nB, π (splitVarY nA nB nZ j) = 0) ∧
    (∀ k : Fin nZ, π (splitVarZ nA nB nZ k) = 0) :=
  ⟨fun j => hX _ (by dsimp only [splitVarY]; omega), fun k => hX _ (by dsimp only [splitVarZ]; omega)⟩

private theorem intVecLocalY_xz_zero {nA nB nZ : Nat} {π : Fin (nA + nB + nZ) → Int}
    (hY : IntVecLocalY π) :
    (∀ i : Fin nA, π (splitVarX nA nB nZ i) = 0) ∧
    (∀ k : Fin nZ, π (splitVarZ nA nB nZ k) = 0) :=
  ⟨fun i => hY _ (Or.inl i.isLt), fun k => hY _ (Or.inr (by dsimp only [splitVarZ]; omega))⟩

private theorem ls0SplitStep_preserves_inv {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (hposA : S.zPosOnlyInA)
    (prev : List (QLineq (nA + nB + nZ))) (gs : List (MRCGate nZ))
    (ws : List (MRCWire nZ)) (prevM : Assignment nZ → List ℚ)
    (s : LS0SplitDAGStep (nA + nB + nZ))
    (hs_val : s.isValid S.toCNF prev = true)
    (hs_loc : IsSplitLocalStep nA nB nZ s)
    (hlenW : ws.length = prev.length)
    (hlenM : ∀ z, (prevM z).length = prev.length)
    (hwfW : ∀ i, i < ws.length → (ws.getD i (.const 0)).valid gs.length = true)
    (hwfG : ∀ i (hi : i < gs.length), gs[i].valid i = true)
    (hinv : ∀ z i, i < prev.length →
      let l := prev.getD i (.zero (nA + nB + nZ))
      let Lz := (ws.getD i (.const 0)).eval z (evalMRCGates z gs [])
      let Mz := (prevM z).getD i 0
      (∀ x, S.evalA x z = true → 0 ≤ qLineqX l x + Lz) ∧
      (∀ y, S.evalB y z = true → 0 ≤ qLineqY l y - Mz) ∧
      (Lz - Mz ≤ qLineqZ l z - l.rhs)) :
    let st' := ls0SplitInterpStep S (gs, ws) s
    let prev' := prev ++ [s.ineq prev]
    let prevM' := fun z => prevM z ++ [ls0SplitMStep S z (prevM z) s]
    st'.2.length = prev'.length ∧
    (∀ z, (prevM' z).length = prev'.length) ∧
    st'.1.length ≤ gs.length + max 2 (maxZLiterals S.clausesA) ∧
    (∀ i, i < st'.2.length → (st'.2.getD i (.const 0)).valid st'.1.length = true) ∧
    (∀ i (hi : i < st'.1.length), st'.1[i].valid i = true) ∧
    (∀ z i, i < prev'.length →
      let l := prev'.getD i (.zero (nA + nB + nZ))
      let Lz := (st'.2.getD i (.const 0)).eval z (evalMRCGates z st'.1 [])
      let Mz := (prevM' z).getD i 0
      (∀ x, S.evalA x z = true → 0 ≤ qLineqX l x + Lz) ∧
      (∀ y, S.evalB y z = true → 0 ≤ qLineqY l y - Mz) ∧
      (Lz - Mz ≤ qLineqZ l z - l.rhs)) := by
  have append_inv : ∀ (gNew : List (MRCGate nZ)) (wNew : MRCWire nZ) (mNew : Assignment nZ → ℚ)
      (hsz : gNew.length ≤ gs.length + max 2 (maxZLiterals S.clausesA))
      (hpref : ∃ extra, gNew = gs ++ extra)
      (hwNew_val : wNew.valid gNew.length = true)
      (hgNew_val : ∀ i (hi : i < gNew.length), gNew[i].valid i = true)
      (hnew_inv : ∀ z,
        let l := s.ineq prev
        let Lz := wNew.eval z (evalMRCGates z gNew [])
        let Mz := mNew z
        (∀ x, S.evalA x z = true → 0 ≤ qLineqX l x + Lz) ∧
        (∀ y, S.evalB y z = true → 0 ≤ qLineqY l y - Mz) ∧
        (Lz - Mz ≤ qLineqZ l z - l.rhs)),
      (ws ++ [wNew]).length = (prev ++ [s.ineq prev]).length ∧
      (∀ z, (prevM z ++ [mNew z]).length = (prev ++ [s.ineq prev]).length) ∧
      gNew.length ≤ gs.length + max 2 (maxZLiterals S.clausesA) ∧
      (∀ i, i < (ws ++ [wNew]).length →
        ((ws ++ [wNew]).getD i (.const 0)).valid gNew.length = true) ∧
      (∀ i (hi : i < gNew.length), gNew[i].valid i = true) ∧
      (∀ z i, i < (prev ++ [s.ineq prev]).length →
        let l := (prev ++ [s.ineq prev]).getD i (.zero (nA + nB + nZ))
        let Lz := ((ws ++ [wNew]).getD i (.const 0)).eval z (evalMRCGates z gNew [])
        let Mz := (prevM z ++ [mNew z]).getD i 0
        (∀ x, S.evalA x z = true → 0 ≤ qLineqX l x + Lz) ∧
        (∀ y, S.evalB y z = true → 0 ≤ qLineqY l y - Mz) ∧
        (Lz - Mz ≤ qLineqZ l z - l.rhs)) := by
    intro gNew wNew mNew hsz ⟨extra, hge⟩ hwNew_val hgNew_val hnew_inv
    have hle : gs.length ≤ gNew.length := by rw [hge, List.length_append]; omega
    refine ⟨by simp [hlenW], fun z => by simp [hlenM z], hsz, ?_, hgNew_val, ?_⟩
    · intro i hi
      rw [List.length_append, List.length_singleton] at hi
      by_cases hlt : i < ws.length
      · rw [getD_append_left hlt (.const 0)]
        exact MRCWire.valid_mono hle (hwfW i hlt)
      · have heq : i = ws.length := by omega
        subst heq; rw [getD_append_right_eq ws wNew (.const 0)]; exact hwNew_val
    · intro z i hi
      rw [List.length_append, List.length_singleton] at hi
      by_cases hlt : i < prev.length
      · have hWlen : ws.length = prev.length := hlenW
        have hMlen : (prevM z).length = prev.length := hlenM z
        have hltW : i < ws.length := by omega
        have hltM : i < (prevM z).length := by omega
        rw [getD_append_left hlt _, getD_append_left hltW (.const 0), getD_append_left hltM 0]
        have hw_ev : (ws.getD i (.const 0)).eval z (evalMRCGates z gNew []) =
            (ws.getD i (.const 0)).eval z (evalMRCGates z gs []) := by
          rw [hge]; exact MRCWire.eval_append z gs extra (hwfW i hltW)
        rw [hw_ev]
        exact hinv z i hlt
      · have heq : i = prev.length := by omega
        subst heq
        rw [getD_append_right_eq prev _ (.zero _)]
        have hw_get : (ws ++ [wNew]).getD prev.length (.const 0) = wNew := by
          have := getD_append_right_eq ws wNew (.const 0); rwa [hlenW] at this
        have hm_get : (prevM z ++ [mNew z]).getD prev.length 0 = mNew z := by
          have := getD_append_right_eq (prevM z) (mNew z) 0; rwa [hlenM z] at this
        rw [hw_get, hm_get]
        exact hnew_inv z
  have add_one_gate : ∀ (g : MRCGate nZ), g.valid gs.length = true →
      let gs1 := gs ++ [g]
      gs1.length ≤ gs.length + max 2 (maxZLiterals S.clausesA) ∧
      (∃ extra, gs1 = gs ++ extra) ∧
      (MRCWire.gate gs.length : MRCWire nZ).valid gs1.length = true ∧
      (∀ i (hi : i < gs1.length), gs1[i].valid i = true) ∧
      (∀ z : Assignment nZ,
        (MRCWire.gate gs.length : MRCWire nZ).eval z (evalMRCGates z gs1 []) =
          g.eval z (evalMRCGates z gs [])) := by
    intro g hg_val
    refine ⟨?_, ⟨[g], rfl⟩, ?_, ?_, fun z => ?_⟩
    · rw [List.length_append, List.length_singleton]
      exact Nat.add_le_add_left (le_trans (by omega) (le_max_left 2 _)) _
    · simp [MRCWire.valid]
    · intro i hi
      rw [List.length_append, List.length_singleton] at hi
      by_cases hlt : i < gs.length
      · rw [List.getElem_append_left hlt]; exact hwfG i hlt
      · have heq : i = gs.length := by omega
        subst heq; simp [hg_val]
    · change (evalMRCGates z (gs ++ [g]) []).getD gs.length 0 = _
      exact evalMRCGates_snoc_getD z gs g
  cases s with
  | axiomClause c =>
      dsimp only [LS0SplitDAGStep.isValid] at hs_val
      have hc_mem : c ∈ S.toCNF := decide_eq_true_eq.mp hs_val
      dsimp only [ls0SplitInterpStep, ls0SplitMStep]
      by_cases hcA : c ∈ S.clausesA
      · simp only [hcA, ↓reduceIte]
        have hcomp := compileAClauseGates_spec gs c hwfG (hposA c hcA)
        rcases hcomp with ⟨⟨extra, hex, hex_len⟩, hcw_val, hcg_val, hcev⟩
        have hsz : (compileAClauseGates gs c).1.length ≤
            gs.length + max 2 (maxZLiterals S.clausesA) := by
          rw [hex, List.length_append]
          exact Nat.add_le_add_left
            (le_trans hex_len (le_trans (length_zVarsOfClause_le_maxZLiterals hcA) (le_max_right _ _))) _
        refine append_inv _ _ _ hsz ⟨extra, hex⟩ hcw_val hcg_val fun z => ?_
        dsimp only [LS0SplitDAGStep.ineq]
        rw [hcev z]
        have hy0 : ∀ y : Assignment nB, qLineqY (QLineq.ofClause c) y = 0 :=
          qLineqY_ofClause_of_isAClause (S.onlyXZ c hcA)
        refine ⟨fun x hxA => ?_, fun y _ => by rw [hy0 y]; simp, by ring_nf; exact le_refl _⟩
        have hsat_c : c.eval (splitAssign x (fun _ => false) z) = true :=
          (CNF.eval_eq_true_iff _ _).mp hxA c hcA
        have hholds : (QLineq.ofClause c).HoldsBool (splitAssign x (fun _ => false) z) :=
          QLineq.ofClause_holdsBool c _ hsat_c
        dsimp only [QLineq.HoldsBool] at hholds
        rw [qLineq_evalBool_splitAssign, hy0 (fun _ => false)] at hholds
        linarith
      · simp only [hcA, ↓reduceIte]
        have hcB : c ∈ S.clausesB := by
          rcases List.mem_append.mp hc_mem with h1 | h2
          · exact False.elim (hcA h1)
          · exact h2
        refine append_inv gs (.const 0) (fun z => (QLineq.ofClause c).rhs - qLineqZ (QLineq.ofClause c) z)
          (Nat.le_add_right _ _) ⟨[], by simp⟩ rfl hwfG fun z => ?_
        dsimp only [LS0SplitDAGStep.ineq, MRCWire.eval]
        have hx0 : ∀ x : Assignment nA, qLineqX (QLineq.ofClause c) x = 0 :=
          qLineqX_ofClause_of_isBClause (S.onlyYZ c hcB)
        refine ⟨fun x _ => by rw [hx0 x]; simp, fun y hyB => ?_, by ring_nf; exact le_refl _⟩
        have hsat_c : c.eval (splitAssign (fun _ => false) y z) = true :=
          (CNF.eval_eq_true_iff _ _).mp hyB c hcB
        have hholds : (QLineq.ofClause c).HoldsBool (splitAssign (fun _ => false) y z) :=
          QLineq.ofClause_holdsBool c _ hsat_c
        dsimp only [QLineq.HoldsBool] at hholds
        rw [qLineq_evalBool_splitAssign, hx0 (fun _ => false)] at hholds
        linarith
  | axiomNonneg v =>
      dsimp only [ls0SplitInterpStep, ls0SplitMStep]
      by_cases hZ : nA + nB ≤ v.val
      · simp only [hZ, ↓reduceDIte]
        refine append_inv gs (.var ⟨v.val - (nA + nB), by omega⟩) (fun _ => 0)
          (Nat.le_add_right _ _) ⟨[], by simp⟩ rfl hwfG fun z => ?_
        dsimp only [LS0SplitDAGStep.ineq, MRCWire.eval]
        have hX0 : ∀ x, qLineqX (.varNonneg v) x = 0 := fun x => by
          rw [qLineqX_varNonneg]; split_ifs with h1 <;> first | omega | rfl
        have hY0 : ∀ y, qLineqY (.varNonneg v) y = 0 := fun y => by
          rw [qLineqY_varNonneg]; split_ifs with h1 <;> first | omega | rfl
        have hrhs : (QLineq.varNonneg v).rhs = 0 := rfl
        refine ⟨fun x _ => ?_, fun y _ => by rw [hY0 y]; norm_num, ?_⟩
        · rw [hX0 x, zero_add]; dsimp only [boolToRat]
          cases z ⟨v.val - (nA + nB), by omega⟩ <;> norm_num
        · rw [qLineqZ_varNonneg, hrhs]; simp only [hZ, ↓reduceDIte, boolToRat, sub_zero]
          exact le_refl _
      · simp only [hZ, ↓reduceDIte]
        refine append_inv gs (.const 0) (fun _ => 0)
          (Nat.le_add_right _ _) ⟨[], by simp⟩ rfl hwfG fun z => ?_
        dsimp only [LS0SplitDAGStep.ineq, MRCWire.eval]
        have hZ0 : qLineqZ (.varNonneg v) z = 0 := by rw [qLineqZ_varNonneg]; simp [hZ]
        have hrhs : (QLineq.varNonneg v).rhs = 0 := rfl
        refine ⟨fun x _ => ?_, fun y _ => ?_, ?_⟩
        · rw [qLineqX_varNonneg]; simp only [add_zero]; split_ifs <;> norm_num
        · rw [qLineqY_varNonneg]; simp only [sub_zero]; split_ifs <;> norm_num
        · rw [hZ0, hrhs]
  | axiomUpper v =>
      dsimp only [ls0SplitInterpStep, ls0SplitMStep]
      by_cases h1 : v.val < nA
      · simp only [h1, ↓reduceIte, ↓reduceDIte]
        refine append_inv gs (.const 1) (fun _ => 0)
          (Nat.le_add_right _ _) ⟨[], by simp⟩ rfl hwfG fun z => ?_
        dsimp only [LS0SplitDAGStep.ineq, MRCWire.eval]
        have hY0 : ∀ y, qLineqY (.varUpper v) y = 0 := fun y => by
          rw [qLineqY_varUpper]; split_ifs with h2 <;> first | omega | norm_num
        have hZ0 : qLineqZ (.varUpper v) z = 0 := by
          rw [qLineqZ_varUpper]; split_ifs with h2 <;> first | omega | norm_num
        have hrhs : (QLineq.varUpper v).rhs = -1 := rfl
        refine ⟨fun x _ => ?_, fun y _ => by rw [hY0 y]; norm_num, ?_⟩
        · rw [qLineqX_varUpper]; simp only [h1, ↓reduceDIte]
          cases x ⟨v.val, h1⟩ <;> norm_num
        · rw [hZ0, hrhs]; simp
      · by_cases h2 : v.val < nA + nB
        · simp only [h1, ↓reduceIte, ↓reduceDIte, h2]
          refine append_inv gs (.const 0) (fun _ => -1)
            (Nat.le_add_right _ _) ⟨[], by simp⟩ rfl hwfG fun z => ?_
          dsimp only [LS0SplitDAGStep.ineq, MRCWire.eval]
          have hX0 : ∀ x, qLineqX (.varUpper v) x = 0 := fun x => by
            rw [qLineqX_varUpper]; simp [h1]
          have hZ0 : qLineqZ (.varUpper v) z = 0 := by
            rw [qLineqZ_varUpper]; split_ifs with h3 <;> first | omega | norm_num
          have hrhs : (QLineq.varUpper v).rhs = -1 := rfl
          refine ⟨fun x _ => by rw [hX0 x]; simp, fun y _ => ?_, ?_⟩
          · rw [qLineqY_varUpper]
            have h12 : nA ≤ v.val ∧ v.val < nA + nB := ⟨Nat.le_of_not_lt h1, h2⟩
            simp only [h12, and_self, ↓reduceDIte]
            cases y ⟨v.val - nA, by omega⟩ <;> norm_num
          · rw [hZ0, hrhs]
        · simp only [h1, ↓reduceIte, ↓reduceDIte, h2]
          refine append_inv gs (.const 0)
            (fun z => boolToRat (z ⟨v.val - (nA + nB), by omega⟩) - 1)
            (Nat.le_add_right _ _) ⟨[], by simp⟩ rfl hwfG fun z => ?_
          dsimp only [LS0SplitDAGStep.ineq, MRCWire.eval]
          have hX0 : ∀ x, qLineqX (.varUpper v) x = 0 := fun x => by
            rw [qLineqX_varUpper]; simp [h1]
          have hY0 : ∀ y, qLineqY (.varUpper v) y = 0 := fun y => by
            rw [qLineqY_varUpper]; split_ifs with h12 <;> first | omega | norm_num
          have hrhs : (QLineq.varUpper v).rhs = -1 := rfl
          refine ⟨fun x _ => by rw [hX0 x]; simp, fun y _ => ?_, ?_⟩
          · rw [hY0 y]; dsimp only [boolToRat]
            cases z ⟨v.val - (nA + nB), by omega⟩ <;> norm_num
          · rw [qLineqZ_varUpper, hrhs]
            have hZ : nA + nB ≤ v.val := Nat.le_of_not_lt h2
            simp only [hZ, ↓reduceDIte, boolToRat]
            cases z ⟨v.val - (nA + nB), by omega⟩ <;> norm_num
  | axiomOne =>
      dsimp only [ls0SplitInterpStep, ls0SplitMStep]
      refine append_inv gs (.const 0) (fun _ => -1)
        (Nat.le_add_right _ _) ⟨[], by simp⟩ rfl hwfG fun z => ?_
      dsimp only [LS0SplitDAGStep.ineq, MRCWire.eval]
      have hrhs : (QLineq.one (nA + nB + nZ)).rhs = -1 := rfl
      have hX0 : ∀ x, qLineqX (.one (nA + nB + nZ)) x = 0 := fun x =>
        qLineqX_of_not_varX _ (fun _ => rfl) x
      have hY0 : ∀ y, qLineqY (.one (nA + nB + nZ)) y = 0 := fun y =>
        qLineqY_of_not_varY _ (fun _ => rfl) y
      have hZ0 : qLineqZ (.one (nA + nB + nZ)) z = 0 :=
        qLineqZ_of_not_varZ _ (fun _ => rfl) z
      refine ⟨fun x _ => by rw [hX0 x]; simp,
        fun y _ => by rw [hY0 y]; norm_num, by rw [hZ0, hrhs]⟩
  | add i j =>
      dsimp only [LS0SplitDAGStep.isValid] at hs_val
      rw [Bool.and_eq_true] at hs_val
      have hi : i < prev.length := decide_eq_true_eq.mp hs_val.1
      have hj : j < prev.length := decide_eq_true_eq.mp hs_val.2
      dsimp only [ls0SplitInterpStep, ls0SplitMStep]
      let g : MRCGate nZ := .binary (· + ·) add_mono_rat_local
        (ws.getD i (.const 0)) (ws.getD j (.const 0))
      have hg_val : g.valid gs.length = true := by
        dsimp only [g, MRCGate.valid]; rw [hwfW i (by omega), hwfW j (by omega)]; rfl
      rcases add_one_gate g hg_val with ⟨hsz, hex, hw_val, hgs_val, hev⟩
      refine append_inv (gs ++ [g]) (.gate gs.length) _ hsz hex hw_val hgs_val fun z => ?_
      dsimp only [LS0SplitDAGStep.ineq]
      rw [hev z]; dsimp only [g, MRCGate.eval]
      obtain ⟨hiA, hiB, hiZ⟩ := hinv z i hi
      obtain ⟨hjA, hjB, hjZ⟩ := hinv z j hj
      refine ⟨fun x hx => by rw [qLineqX_add]; linarith [hiA x hx, hjA x hx],
        fun y hy => by rw [qLineqY_add]; linarith [hiB y hy, hjB y hy], ?_⟩
      rw [qLineqZ_add]; change _ ≤ _ - ((prev.getD i _).rhs + (prev.getD j _).rhs); linarith
  | scale c i =>
      dsimp only [LS0SplitDAGStep.isValid] at hs_val
      rw [Bool.and_eq_true] at hs_val
      have hi : i < prev.length := decide_eq_true_eq.mp hs_val.1
      have hc : 0 ≤ c := decide_eq_true_eq.mp hs_val.2
      dsimp only [ls0SplitInterpStep, ls0SplitMStep]
      let g : MRCGate nZ := .unary (fun r => max 0 c * r)
        (fun _ _ h => mul_le_mul_of_nonneg_left h (le_max_left 0 c)) (ws.getD i (.const 0))
      have hg_val : g.valid gs.length = true := hwfW i (by omega)
      rcases add_one_gate g hg_val with ⟨hsz, hex, hw_val, hgs_val, hev⟩
      refine append_inv (gs ++ [g]) (.gate gs.length) _ hsz hex hw_val hgs_val fun z => ?_
      dsimp only [LS0SplitDAGStep.ineq]
      rw [hev z]; dsimp only [g, MRCGate.eval]; rw [max_eq_right hc]
      obtain ⟨hiA, hiB, hiZ⟩ := hinv z i hi
      refine ⟨fun x hx => by rw [qLineqX_scale]; have := mul_le_mul_of_nonneg_left (hiA x hx) hc; linarith,
        fun y hy => by rw [qLineqY_scale]; have := mul_le_mul_of_nonneg_left (hiB y hy) hc; linarith, ?_⟩
      rw [qLineqZ_scale]; change c * _ - c * _ ≤ c * _ - c * (prev.getD i _).rhs
      have := mul_le_mul_of_nonneg_left hiZ hc; linarith
  | cgDiv d i =>
      dsimp only [LS0SplitDAGStep.isValid] at hs_val
      rw [Bool.and_eq_true] at hs_val
      have hi : i < prev.length := decide_eq_true_eq.mp hs_val.1
      have hm : (prev.getD i (.zero (nA + nB + nZ))).isIntMultiple d = true := hs_val.2
      have hd_pos : 0 < d := by
        dsimp only [QLineq.isIntMultiple] at hm; rw [Bool.and_eq_true] at hm
        exact decide_eq_true_eq.mp hm.1
      have hd_one : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd_pos
      have hd_qpos : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd_pos
      have hne : (d : ℚ) ≠ 0 := ne_of_gt hd_qpos
      dsimp only [ls0SplitInterpStep, ls0SplitMStep]
      let dQ : ℚ := max 1 (d : ℚ)
      let g : MRCGate nZ := .unary (fun r => ((⌊r / dQ⌋ : Int) : ℚ))
        (fun _ _ h => floor_div_mono_rat_local (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)) _ _ h)
        (ws.getD i (.const 0))
      have hg_val : g.valid gs.length = true := hwfW i (by omega)
      rcases add_one_gate g hg_val with ⟨hsz, hex, hw_val, hgs_val, hev⟩
      refine append_inv (gs ++ [g]) (.gate gs.length) _ hsz hex hw_val hgs_val fun z => ?_
      dsimp only [LS0SplitDAGStep.ineq]
      rw [hev z]; dsimp only [g, MRCGate.eval]
      rw [show dQ = (d : ℚ) from max_eq_right hd_one]
      obtain ⟨hiA, hiB, hiZ⟩ := hinv z i hi
      let l₀ := prev.getD i (.zero (nA + nB + nZ))
      let L₀ := (ws.getD i (.const 0)).eval z (evalMRCGates z gs [])
      let M₀ := (prevM z).getD i 0
      refine ⟨fun x hx => ?_, fun y hy => ?_, ?_⟩
      · obtain ⟨mx, hmx⟩ := qLineqX_cgDiv_isInt l₀ x
        rw [hmx]
        have h2 : qLineqX l₀ x = (mx : ℚ) * (d : ℚ) := by
          have := qLineqX_cgDiv_eq hm x; rw [hmx] at this
          have hmul := congrArg (· * (d : ℚ)) this
          simpa [l₀, div_mul_cancel₀ _ hne] using hmul.symm
        have h0 : -(mx : ℚ) ≤ L₀ / (d : ℚ) := by
          have h1 : 0 ≤ (mx : ℚ) * (d : ℚ) + L₀ := by rw [← h2]; exact hiA x hx
          have hdiv := div_le_div_of_nonneg_right (by linarith : -(mx : ℚ) * (d : ℚ) ≤ L₀) (le_of_lt hd_qpos)
          have hEq : -(mx : ℚ) * (d : ℚ) / (d : ℚ) = -(mx : ℚ) := by field_simp [hne]
          linarith
        have hfl : -mx ≤ ⌊L₀ / (d : ℚ)⌋ := Int.le_floor.mpr (by push_cast; exact h0)
        have hflQ : ((-mx : Int) : ℚ) ≤ ((⌊L₀ / (d : ℚ)⌋ : Int) : ℚ) := by exact_mod_cast hfl
        push_cast at hflQ; linarith
      · obtain ⟨my, hmy⟩ := qLineqY_cgDiv_isInt l₀ y
        rw [hmy]
        have h2 : qLineqY l₀ y = (my : ℚ) * (d : ℚ) := by
          have := qLineqY_cgDiv_eq hm y; rw [hmy] at this
          have hmul := congrArg (· * (d : ℚ)) this
          simpa [l₀, div_mul_cancel₀ _ hne] using hmul.symm
        have h0 : M₀ / (d : ℚ) ≤ (my : ℚ) := by
          have h1 : M₀ ≤ (my : ℚ) * (d : ℚ) := by have := hiB y hy; rw [← h2]; linarith
          have hdiv := div_le_div_of_nonneg_right h1 (le_of_lt hd_qpos)
          have hEq : (my : ℚ) * (d : ℚ) / (d : ℚ) = (my : ℚ) := by field_simp [hne]
          linarith
        have hcl : ⌈M₀ / (d : ℚ)⌉ ≤ my := Int.ceil_le.mpr h0
        have hclQ : ((⌈M₀ / (d : ℚ)⌉ : Int) : ℚ) ≤ (my : ℚ) := by exact_mod_cast hcl
        linarith
      · obtain ⟨mz, hmz⟩ := qLineqZ_cgDiv_isInt l₀ z
        rw [hmz]
        have h2 : qLineqZ l₀ z = (mz : ℚ) * (d : ℚ) := by
          have := qLineqZ_cgDiv_eq hm z; rw [hmz] at this
          have hmul := congrArg (· * (d : ℚ)) this
          simpa [l₀, div_mul_cancel₀ _ hne] using hmul.symm
        have hbal : L₀ - M₀ ≤ (mz : ℚ) * (d : ℚ) - l₀.rhs := by rw [← h2]; exact hiZ
        have hdiv := div_le_div_of_nonneg_right hbal (le_of_lt hd_qpos)
        have hsub : ((mz : ℚ) * (d : ℚ) - l₀.rhs) / (d : ℚ) = (mz : ℚ) - l₀.rhs / (d : ℚ) := by
          field_simp [hne]
        rw [hsub, sub_div] at hdiv
        have hfl : ((⌊L₀ / (d : ℚ)⌋ : Int) : ℚ) ≤ L₀ / (d : ℚ) := Int.floor_le _
        have hcl : M₀ / (d : ℚ) ≤ ((⌈M₀ / (d : ℚ)⌉ : Int) : ℚ) := Int.le_ceil _
        have hrhs_ge : l₀.rhs / (d : ℚ) ≤
            ((⌈M₀ / (d : ℚ)⌉ + mz - ⌊L₀ / (d : ℚ)⌋ : Int) : ℚ) := by push_cast; linarith
        have hrhsQ : ((⌈l₀.rhs / (d : ℚ)⌉ : Int) : ℚ) ≤
            ((⌈M₀ / (d : ℚ)⌉ + mz - ⌊L₀ / (d : ℚ)⌋ : Int) : ℚ) := by
          exact_mod_cast Int.ceil_le.mpr hrhs_ge
        push_cast at hrhsQ
        change ((⌊L₀ / (d : ℚ)⌋ : Int) : ℚ) - ((⌈M₀ / (d : ℚ)⌉ : Int) : ℚ) ≤
          (mz : ℚ) - ((⌈l₀.rhs / (d : ℚ)⌉ : Int) : ℚ)
        linarith
  | branchVar v i₀ i₁ α β target =>
      dsimp only [LS0SplitDAGStep.isValid] at hs_val
      simp only [Bool.and_eq_true, decide_eq_true_eq, QLineq.beq_iff] at hs_val
      rcases hs_val with ⟨⟨⟨⟨⟨hi0, hi1⟩, _hα⟩, _hβ⟩, hline0⟩, hline1⟩
      dsimp only [IsSplitLocalStep] at hs_loc
      dsimp only [ls0SplitInterpStep, ls0SplitMStep]
      by_cases hX : v.val < nA
      · simp only [hX, ↓reduceIte]
        let g : MRCGate nZ := .binary (fun a b => max a (b - β))
          (fun _ _ _ _ ha hb => max_le_max ha (sub_le_sub_right hb β))
          (ws.getD i₀ (.const 0)) (ws.getD i₁ (.const 0))
        have hg_val : g.valid gs.length = true := by
          dsimp only [g, MRCGate.valid]; rw [hwfW i₀ (by omega), hwfW i₁ (by omega)]; rfl
        rcases add_one_gate g hg_val with ⟨hsz, hex, hw_val, hgs_val, hev⟩
        refine append_inv (gs ++ [g]) (.gate gs.length) _ hsz hex hw_val hgs_val fun z => ?_
        dsimp only [LS0SplitDAGStep.ineq]
        rw [hev z]; dsimp only [g, MRCGate.eval]
        obtain ⟨h0A, h0B, h0Z⟩ := hinv z i₀ hi0
        obtain ⟨h1A, h1B, h1Z⟩ := hinv z i₁ hi1
        rw [hline0] at h0A h0B h0Z; rw [hline1] at h1A h1B h1Z
        have hY0 : ∀ y, qLineqY (target.addVarTerm v α 0) y = qLineqY target y := fun y => by
          rw [qLineqY_addVarTerm]; split_ifs with h <;> first | omega | ring
        have hY1 : ∀ y, qLineqY (target.addVarTerm v (-β) (-β)) y = qLineqY target y := fun y => by
          rw [qLineqY_addVarTerm]; split_ifs with h <;> first | omega | ring
        have hZ0 : qLineqZ (target.addVarTerm v α 0) z = qLineqZ target z := by
          rw [qLineqZ_addVarTerm]; split_ifs with h <;> first | omega | ring
        have hZ1 : qLineqZ (target.addVarTerm v (-β) (-β)) z = qLineqZ target z := by
          rw [qLineqZ_addVarTerm]; split_ifs with h <;> first | omega | ring
        refine ⟨fun x hx => ?_, fun y hy => ?_, ?_⟩
        · by_cases hxv : x ⟨v.val, hX⟩ = true
          · have h1 := h1A x hx
            rw [qLineqX_addVarTerm] at h1
            simp only [hX, ↓reduceDIte, hxv, ↓reduceIte] at h1
            have := le_max_right ((ws.getD i₀ (.const 0)).eval z (evalMRCGates z gs []))
              ((ws.getD i₁ (.const 0)).eval z (evalMRCGates z gs []) - β)
            linarith
          · have hxf : x ⟨v.val, hX⟩ = false := Bool.eq_false_iff.mpr hxv
            have h0 := h0A x hx
            rw [qLineqX_addVarTerm] at h0
            simp only [hX, ↓reduceDIte, hxf, Bool.false_eq_true, ↓reduceIte, add_zero] at h0
            have := le_max_left ((ws.getD i₀ (.const 0)).eval z (evalMRCGates z gs []))
              ((ws.getD i₁ (.const 0)).eval z (evalMRCGates z gs []) - β)
            linarith
        · have hb0 := h0B y hy; have hb1 := h1B y hy
          rw [hY0] at hb0; rw [hY1] at hb1
          have hle : max ((prevM z).getD i₀ 0) ((prevM z).getD i₁ 0) ≤ qLineqY target y :=
            max_le (by linarith) (by linarith)
          linarith
        · rw [hZ0] at h0Z; rw [hZ1] at h1Z
          have hr0 : (target.addVarTerm v α 0).rhs = target.rhs := by
            dsimp only [QLineq.addVarTerm]; ring
          have hr1 : (target.addVarTerm v (-β) (-β)).rhs = target.rhs - β := by
            dsimp only [QLineq.addVarTerm]; ring
          rw [hr0] at h0Z; rw [hr1] at h1Z
          have hc0 : (ws.getD i₀ (.const 0)).eval z (evalMRCGates z gs []) -
              max ((prevM z).getD i₀ 0) ((prevM z).getD i₁ 0) ≤ qLineqZ target z - target.rhs := by
            have := le_max_left ((prevM z).getD i₀ 0) ((prevM z).getD i₁ 0); linarith
          have hc1 : ((ws.getD i₁ (.const 0)).eval z (evalMRCGates z gs []) - β) -
              max ((prevM z).getD i₀ 0) ((prevM z).getD i₁ 0) ≤ qLineqZ target z - target.rhs := by
            have := le_max_right ((prevM z).getD i₀ 0) ((prevM z).getD i₁ 0); linarith
          rcases le_total ((ws.getD i₀ (.const 0)).eval z (evalMRCGates z gs []))
              ((ws.getD i₁ (.const 0)).eval z (evalMRCGates z gs []) - β) with hm | hm
          · rw [max_eq_right hm]; exact hc1
          · rw [max_eq_left hm]; exact hc0
      · by_cases hYlt : v.val < nA + nB
        · have hY : nA ≤ v.val ∧ v.val < nA + nB := ⟨Nat.le_of_not_lt hX, hYlt⟩
          simp only [hX, hYlt, ↓reduceIte, ↓reduceDIte]
          let g : MRCGate nZ := .binary min (fun _ _ _ _ ha hb => min_le_min ha hb)
            (ws.getD i₀ (.const 0)) (ws.getD i₁ (.const 0))
          have hg_val : g.valid gs.length = true := by
            dsimp only [g, MRCGate.valid]; rw [hwfW i₀ (by omega), hwfW i₁ (by omega)]; rfl
          rcases add_one_gate g hg_val with ⟨hsz, hex, hw_val, hgs_val, hev⟩
          refine append_inv (gs ++ [g]) (.gate gs.length) _ hsz hex hw_val hgs_val fun z => ?_
          dsimp only [LS0SplitDAGStep.ineq]
          rw [hev z]; dsimp only [g, MRCGate.eval]
          obtain ⟨h0A, h0B, h0Z⟩ := hinv z i₀ hi0
          obtain ⟨h1A, h1B, h1Z⟩ := hinv z i₁ hi1
          rw [hline0] at h0A h0B h0Z; rw [hline1] at h1A h1B h1Z
          have hX0 : ∀ x, qLineqX (target.addVarTerm v α 0) x = qLineqX target x := fun x => by
            rw [qLineqX_addVarTerm]; simp [hX]
          have hX1 : ∀ x, qLineqX (target.addVarTerm v (-β) (-β)) x = qLineqX target x := fun x => by
            rw [qLineqX_addVarTerm]; simp [hX]
          have hZ0 : qLineqZ (target.addVarTerm v α 0) z = qLineqZ target z := by
            rw [qLineqZ_addVarTerm]; split_ifs with h <;> first | omega | ring
          have hZ1 : qLineqZ (target.addVarTerm v (-β) (-β)) z = qLineqZ target z := by
            rw [qLineqZ_addVarTerm]; split_ifs with h <;> first | omega | ring
          refine ⟨fun x hx => ?_, fun y hy => ?_, ?_⟩
          · have ha0 := h0A x hx; have ha1 := h1A x hx
            rw [hX0] at ha0; rw [hX1] at ha1
            have := le_min
              (by linarith : -qLineqX target x ≤ (ws.getD i₀ (.const 0)).eval z (evalMRCGates z gs []))
              (by linarith : -qLineqX target x ≤ (ws.getD i₁ (.const 0)).eval z (evalMRCGates z gs []))
            linarith
          · by_cases hyv : y ⟨v.val - nA, by omega⟩ = true
            · have h1 := h1B y hy; rw [qLineqY_addVarTerm] at h1
              simp only [hY, and_self, ↓reduceDIte, hyv, ↓reduceIte] at h1
              have := min_le_right ((prevM z).getD i₀ 0) ((prevM z).getD i₁ 0 + β); linarith
            · have hyf : y ⟨v.val - nA, by omega⟩ = false := Bool.eq_false_iff.mpr hyv
              have h0 := h0B y hy; rw [qLineqY_addVarTerm] at h0
              simp only [hY, and_self, ↓reduceDIte, hyf, Bool.false_eq_true, ↓reduceIte] at h0
              have := min_le_left ((prevM z).getD i₀ 0) ((prevM z).getD i₁ 0 + β); linarith
          · rw [hZ0] at h0Z; rw [hZ1] at h1Z
            have hr0 : (target.addVarTerm v α 0).rhs = target.rhs := by
              dsimp only [QLineq.addVarTerm]; ring
            have hr1 : (target.addVarTerm v (-β) (-β)).rhs = target.rhs - β := by
              dsimp only [QLineq.addVarTerm]; ring
            rw [hr0] at h0Z; rw [hr1] at h1Z
            have hc0 : min ((ws.getD i₀ (.const 0)).eval z (evalMRCGates z gs []))
                ((ws.getD i₁ (.const 0)).eval z (evalMRCGates z gs [])) - (prevM z).getD i₀ 0 ≤
                qLineqZ target z - target.rhs := by
              have := min_le_left ((ws.getD i₀ (.const 0)).eval z (evalMRCGates z gs []))
                ((ws.getD i₁ (.const 0)).eval z (evalMRCGates z gs [])); linarith
            have hc1 : min ((ws.getD i₀ (.const 0)).eval z (evalMRCGates z gs []))
                ((ws.getD i₁ (.const 0)).eval z (evalMRCGates z gs [])) - ((prevM z).getD i₁ 0 + β) ≤
                qLineqZ target z - target.rhs := by
              have := min_le_right ((ws.getD i₀ (.const 0)).eval z (evalMRCGates z gs []))
                ((ws.getD i₁ (.const 0)).eval z (evalMRCGates z gs [])); linarith
            rcases le_total ((prevM z).getD i₀ 0) ((prevM z).getD i₁ 0 + β) with hm | hm
            · rw [min_eq_left hm]; exact hc0
            · rw [min_eq_right hm]; exact hc1
        · have hZ : nA + nB ≤ v.val := Nat.le_of_not_lt hYlt
          simp only [hX, hYlt, ↓reduceIte, ↓reduceDIte]
          let w₀ := ws.getD i₀ (.const 0)
          let w₁ := ws.getD i₁ (.const 0)
          let k : Fin nZ := ⟨v.val - (nA + nB), by have := v.isLt; omega⟩
          let vmax : ℚ := w₁.eval (fun _ => true) (evalMRCGates (fun _ => true) gs [])
          let g₁ : MRCGate nZ := .binary (fun a r => if r ≤ 0 then a else max a vmax)
            (fun a₁ a₂ b₁ b₂ ha hb => by
              by_cases h1 : b₁ ≤ 0 <;> by_cases h2 : b₂ ≤ 0
              · simp only [h1, h2, ↓reduceIte]; exact ha
              · simp only [h1, h2, ↓reduceIte]; exact le_trans ha (le_max_left _ _)
              · linarith
              · simp only [h1, h2, ↓reduceIte]; exact max_le_max ha (le_refl vmax))
            w₀ (.var k)
          let g₂ : MRCGate nZ := .binary min (fun _ _ _ _ ha hb => min_le_min ha hb)
            (.gate gs.length) w₁
          have hg₁_val : g₁.valid gs.length = true := by
            dsimp only [g₁, MRCGate.valid]
            rw [hwfW i₀ (by omega)]; rfl
          have hg₂_val : g₂.valid (gs.length + 1) = true := by
            dsimp only [g₂, MRCGate.valid]
            have h1 : MRCWire.valid (gs.length + 1) w₁ = true :=
              MRCWire.valid_mono (Nat.le_succ _) (hwfW i₁ (by omega))
            rw [h1]; simp [MRCWire.valid]
          let gs2 := gs ++ [g₁, g₂]
          have hsz2 : gs2.length ≤ gs.length + max 2 (maxZLiterals S.clausesA) := by
            dsimp only [gs2]; rw [List.length_append]; exact Nat.add_le_add_left (le_max_left 2 _) _
          have hw2_val : (MRCWire.gate (gs.length + 1) : MRCWire nZ).valid gs2.length = true := by
            simp [gs2, MRCWire.valid]
          have hgs2_val : ∀ i (hi : i < gs2.length), gs2[i].valid i = true := by
            intro i hi
            dsimp only [gs2] at hi ⊢
            by_cases h1 : i < gs.length
            · rw [List.getElem_append_left h1]; exact hwfG i h1
            · by_cases h2 : i = gs.length
              · subst h2
                rw [List.getElem_append_right (Nat.le_refl _)]
                simpa using hg₁_val
              · have h3 : i = gs.length + 1 := by
                  rw [List.length_append, List.length_cons, List.length_singleton] at hi; omega
                subst h3
                rw [List.getElem_append_right (by omega : gs.length ≤ gs.length + 1)]
                simpa [show gs.length + 1 - gs.length = 1 by omega] using hg₂_val
          refine append_inv gs2 (.gate (gs.length + 1)) _ hsz2 ⟨[g₁, g₂], rfl⟩
            hw2_val hgs2_val fun z => ?_
          dsimp only [LS0SplitDAGStep.ineq]
          have hev2 : (MRCWire.gate (gs.length + 1) : MRCWire nZ).eval z
              (evalMRCGates z gs2 []) =
              min (if boolToRat (z k) ≤ 0 then w₀.eval z (evalMRCGates z gs [])
                   else max (w₀.eval z (evalMRCGates z gs [])) vmax)
                  (w₁.eval z (evalMRCGates z gs [])) := by
            have hsplit : gs2 = (gs ++ [g₁]) ++ [g₂] := by simp [gs2]
            have hlen1 : gs.length + 1 = (gs ++ [g₁]).length := by simp
            rw [hsplit, hlen1]
            change (evalMRCGates z ((gs ++ [g₁]) ++ [g₂]) []).getD (gs ++ [g₁]).length 0 = _
            rw [evalMRCGates_snoc_getD]
            dsimp only [g₂, MRCGate.eval]
            have hev1 : (MRCWire.gate gs.length : MRCWire nZ).eval z (evalMRCGates z (gs ++ [g₁]) []) =
                g₁.eval z (evalMRCGates z gs []) := by
              change (evalMRCGates z (gs ++ [g₁]) []).getD gs.length 0 = _
              exact evalMRCGates_snoc_getD z gs g₁
            have hevw1 : w₁.eval z (evalMRCGates z (gs ++ [g₁]) []) =
                w₁.eval z (evalMRCGates z gs []) :=
              MRCWire.eval_append z gs [g₁] (hwfW i₁ (by omega))
            rw [hev1, hevw1]
            rfl
          rw [hev2]
          obtain ⟨h0A, h0B, h0Z⟩ := hinv z i₀ hi0
          obtain ⟨h1A, h1B, h1Z⟩ := hinv z i₁ hi1
          rw [hline0] at h0A h0B h0Z; rw [hline1] at h1A h1B h1Z
          have hX0 : ∀ x, qLineqX (target.addVarTerm v α 0) x = qLineqX target x := fun x => by
            rw [qLineqX_addVarTerm]; simp [hX]
          have hX1 : ∀ x, qLineqX (target.addVarTerm v (-β) (-β)) x = qLineqX target x := fun x => by
            rw [qLineqX_addVarTerm]; simp [hX]
          have hY0 : ∀ y, qLineqY (target.addVarTerm v α 0) y = qLineqY target y := fun y => by
            rw [qLineqY_addVarTerm]; split_ifs with h <;> first | omega | ring
          have hY1 : ∀ y, qLineqY (target.addVarTerm v (-β) (-β)) y = qLineqY target y := fun y => by
            rw [qLineqY_addVarTerm]; split_ifs with h <;> first | omega | ring
          have hZ0 : qLineqZ (target.addVarTerm v α 0) z =
              qLineqZ target z + if z k = true then α else 0 := by
            rw [qLineqZ_addVarTerm]; simp [hZ, k]
          have hZ1 : qLineqZ (target.addVarTerm v (-β) (-β)) z =
              qLineqZ target z + if z k = true then -β else 0 := by
            rw [qLineqZ_addVarTerm]; simp [hZ, k]
          have hr0 : (target.addVarTerm v α 0).rhs = target.rhs := by
            dsimp only [QLineq.addVarTerm]; ring
          have hr1 : (target.addVarTerm v (-β) (-β)).rhs = target.rhs - β := by
            dsimp only [QLineq.addVarTerm]; ring
          have hvmax : w₁.eval z (evalMRCGates z gs []) ≤ vmax :=
            ({ gates := gs, output := w₁ } : MonotoneRealCircuit nZ).eval_monotone (fun _ _ => rfl)
          cases hzk : z k with
          | false =>
              have hle0 : boolToRat false ≤ 0 := by simp [boolToRat]
              simp only [hle0, ↓reduceIte]
              refine ⟨fun x hx => ?_, fun y hy => ?_, ?_⟩
              · have ha0 := h0A x hx; have ha1 := h1A x hx
                rw [hX0] at ha0; rw [hX1] at ha1
                have := le_min
                  (by linarith : -qLineqX target x ≤ w₀.eval z (evalMRCGates z gs []))
                  (by linarith : -qLineqX target x ≤ w₁.eval z (evalMRCGates z gs []))
                linarith
              · have hb0 := h0B y hy; rw [hY0] at hb0; exact hb0
              · rw [hZ0, hr0, hzk] at h0Z
                simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at h0Z
                have := min_le_left (w₀.eval z (evalMRCGates z gs []))
                  (w₁.eval z (evalMRCGates z gs []))
                linarith
          | true =>
              have hnotle : ¬ (boolToRat true ≤ 0) := by simp [boolToRat]
              have hmin_eq : min (max (w₀.eval z (evalMRCGates z gs [])) vmax)
                  (w₁.eval z (evalMRCGates z gs [])) = w₁.eval z (evalMRCGates z gs []) :=
                min_eq_right (le_trans hvmax (le_max_right _ _))
              simp only [hnotle, Bool.true_eq_false, ↓reduceIte, hmin_eq]
              refine ⟨fun x hx => ?_, fun y hy => ?_, ?_⟩
              · have ha1 := h1A x hx; rw [hX1] at ha1; exact ha1
              · have hb1 := h1B y hy; rw [hY1] at hb1; exact hb1
              · rw [hZ1, hr1, hzk] at h1Z
                simp only [↓reduceIte] at h1Z
                linarith
  | splitCut π π₀ i₀ i₁ α β target =>
      dsimp only [LS0SplitDAGStep.isValid] at hs_val
      simp only [Bool.and_eq_true, decide_eq_true_eq, QLineq.beq_iff] at hs_val
      rcases hs_val with ⟨⟨⟨⟨⟨hi0, hi1⟩, hα⟩, hβ⟩, hline0⟩, hline1⟩
      dsimp only [IsSplitLocalStep] at hs_loc
      dsimp only [ls0SplitInterpStep, ls0SplitMStep]
      by_cases hXbool : isIntVecLocalXBool π = true
      · simp only [hXbool, ↓reduceIte]
        have hlocX : IntVecLocalX π := isIntVecLocalXBool_iff.mp hXbool
        obtain ⟨hy_zero, hz_zero⟩ := intVecLocalX_yz_zero hlocX
        let c₀ : ℚ := α * (π₀ : ℚ)
        let c₁ : ℚ := β * ((π₀ + 1 : Int) : ℚ)
        let g : MRCGate nZ := .binary (fun a b => max (a + c₀) (b - c₁))
          (fun _ _ _ _ ha hb => max_le_max (by linarith) (sub_le_sub_right hb c₁))
          (ws.getD i₀ (.const 0)) (ws.getD i₁ (.const 0))
        have hg_val : g.valid gs.length = true := by
          dsimp only [g, MRCGate.valid]; rw [hwfW i₀ (by omega), hwfW i₁ (by omega)]; rfl
        rcases add_one_gate g hg_val with ⟨hsz, hex, hw_val, hgs_val, hev⟩
        refine append_inv (gs ++ [g]) (.gate gs.length) _ hsz hex hw_val hgs_val fun z => ?_
        dsimp only [LS0SplitDAGStep.ineq]
        rw [hev z]; dsimp only [g, MRCGate.eval]
        obtain ⟨h0A, h0B, h0Z⟩ := hinv z i₀ hi0
        obtain ⟨h1A, h1B, h1Z⟩ := hinv z i₁ hi1
        rw [hline0] at h0A h0B h0Z; rw [hline1] at h1A h1B h1Z
        rw [neg_mul] at h1A h1B h1Z
        have hY0 : ∀ y, qLineqY (target.addIntLin π α c₀) y = qLineqY target y := fun y => by
          rw [qLineqY_addIntLin, intSum_zero_of_all (fun j _ => by simp [hy_zero j])]; simp
        have hY1 : ∀ y, qLineqY (target.addIntLin π (-β) (-c₁)) y = qLineqY target y := fun y => by
          rw [qLineqY_addIntLin, intSum_zero_of_all (fun j _ => by simp [hy_zero j])]; simp
        have hZ0 : qLineqZ (target.addIntLin π α c₀) z = qLineqZ target z := by
          rw [qLineqZ_addIntLin, intSum_zero_of_all (fun k _ => by simp [hz_zero k])]; simp
        have hZ1 : qLineqZ (target.addIntLin π (-β) (-c₁)) z = qLineqZ target z := by
          rw [qLineqZ_addIntLin, intSum_zero_of_all (fun k _ => by simp [hz_zero k])]; simp
        refine ⟨fun x hx => ?_, fun y hy => ?_, ?_⟩
        · let px : Int := intSum (List.finRange nA) (fun i => if x i then π (splitVarX nA nB nZ i) else 0)
          rcases le_or_gt px π₀ with hpx | hpx
          · have hpxQ : (px : ℚ) ≤ (π₀ : ℚ) := by exact_mod_cast hpx
            have h0 := h0A x hx; rw [qLineqX_addIntLin] at h0
            change 0 ≤ qLineqX target x + α * (px : ℚ) +
              (ws.getD i₀ (.const 0)).eval z (evalMRCGates z gs []) at h0
            have hmul : α * (px : ℚ) ≤ c₀ := mul_le_mul_of_nonneg_left hpxQ (le_of_lt hα)
            have := le_max_left ((ws.getD i₀ (.const 0)).eval z (evalMRCGates z gs []) + c₀)
              ((ws.getD i₁ (.const 0)).eval z (evalMRCGates z gs []) - c₁)
            linarith
          · have hpx1 : π₀ + 1 ≤ px := hpx
            have hpxQ : ((π₀ + 1 : Int) : ℚ) ≤ (px : ℚ) := by exact_mod_cast hpx1
            have h1 := h1A x hx; rw [qLineqX_addIntLin] at h1
            change 0 ≤ qLineqX target x + (-β) * (px : ℚ) +
              (ws.getD i₁ (.const 0)).eval z (evalMRCGates z gs []) at h1
            rw [neg_mul] at h1
            have hmul : c₁ ≤ β * (px : ℚ) := mul_le_mul_of_nonneg_left hpxQ (le_of_lt hβ)
            have := le_max_right ((ws.getD i₀ (.const 0)).eval z (evalMRCGates z gs []) + c₀)
              ((ws.getD i₁ (.const 0)).eval z (evalMRCGates z gs []) - c₁)
            linarith
        · have hb0 := h0B y hy; have hb1 := h1B y hy
          rw [hY0] at hb0; rw [hY1] at hb1
          have hle : max ((prevM z).getD i₀ 0) ((prevM z).getD i₁ 0) ≤ qLineqY target y :=
            max_le (by linarith) (by linarith)
          linarith
        · rw [hZ0] at h0Z; rw [hZ1] at h1Z
          have hr0 : (target.addIntLin π α c₀).rhs = target.rhs + c₀ := rfl
          have hr1 : (target.addIntLin π (-β) (-c₁)).rhs = target.rhs - c₁ := by
            dsimp only [QLineq.addIntLin, c₁]; ring
          rw [hr0] at h0Z; rw [hr1] at h1Z
          have hc0 : ((ws.getD i₀ (.const 0)).eval z (evalMRCGates z gs []) + c₀) -
              max ((prevM z).getD i₀ 0) ((prevM z).getD i₁ 0) ≤ qLineqZ target z - target.rhs := by
            have := le_max_left ((prevM z).getD i₀ 0) ((prevM z).getD i₁ 0); linarith
          have hc1 : ((ws.getD i₁ (.const 0)).eval z (evalMRCGates z gs []) - c₁) -
              max ((prevM z).getD i₀ 0) ((prevM z).getD i₁ 0) ≤ qLineqZ target z - target.rhs := by
            have := le_max_right ((prevM z).getD i₀ 0) ((prevM z).getD i₁ 0); linarith
          rcases le_total ((ws.getD i₀ (.const 0)).eval z (evalMRCGates z gs []) + c₀)
              ((ws.getD i₁ (.const 0)).eval z (evalMRCGates z gs []) - c₁) with hm | hm
          · rw [max_eq_right hm]; exact hc1
          · rw [max_eq_left hm]; exact hc0
      · have hlocY : IntVecLocalY π := by
          rcases hs_loc with hX | hY
          · exact False.elim (hXbool (isIntVecLocalXBool_iff.mpr hX))
          · exact hY
        simp only [Bool.eq_false_iff.mpr hXbool, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hx_zero, hz_zero⟩ := intVecLocalY_xz_zero hlocY
        let c₀ : ℚ := α * (π₀ : ℚ)
        let c₁ : ℚ := β * ((π₀ + 1 : Int) : ℚ)
        let g : MRCGate nZ := .binary min (fun _ _ _ _ ha hb => min_le_min ha hb)
          (ws.getD i₀ (.const 0)) (ws.getD i₁ (.const 0))
        have hg_val : g.valid gs.length = true := by
          dsimp only [g, MRCGate.valid]; rw [hwfW i₀ (by omega), hwfW i₁ (by omega)]; rfl
        rcases add_one_gate g hg_val with ⟨hsz, hex, hw_val, hgs_val, hev⟩
        refine append_inv (gs ++ [g]) (.gate gs.length) _ hsz hex hw_val hgs_val fun z => ?_
        dsimp only [LS0SplitDAGStep.ineq]
        rw [hev z]; dsimp only [g, MRCGate.eval]
        obtain ⟨h0A, h0B, h0Z⟩ := hinv z i₀ hi0
        obtain ⟨h1A, h1B, h1Z⟩ := hinv z i₁ hi1
        rw [hline0] at h0A h0B h0Z; rw [hline1] at h1A h1B h1Z
        rw [neg_mul] at h1A h1B h1Z
        have hX0 : ∀ x, qLineqX (target.addIntLin π α c₀) x = qLineqX target x := fun x => by
          rw [qLineqX_addIntLin, intSum_zero_of_all (fun i _ => by simp [hx_zero i])]; simp
        have hX1 : ∀ x, qLineqX (target.addIntLin π (-β) (-c₁)) x = qLineqX target x := fun x => by
          rw [qLineqX_addIntLin, intSum_zero_of_all (fun i _ => by simp [hx_zero i])]; simp
        have hZ0 : qLineqZ (target.addIntLin π α c₀) z = qLineqZ target z := by
          rw [qLineqZ_addIntLin, intSum_zero_of_all (fun k _ => by simp [hz_zero k])]; simp
        have hZ1 : qLineqZ (target.addIntLin π (-β) (-c₁)) z = qLineqZ target z := by
          rw [qLineqZ_addIntLin, intSum_zero_of_all (fun k _ => by simp [hz_zero k])]; simp
        refine ⟨fun x hx => ?_, fun y hy => ?_, ?_⟩
        · have ha0 := h0A x hx; have ha1 := h1A x hx
          rw [hX0] at ha0; rw [hX1] at ha1
          have := le_min
            (by linarith : -qLineqX target x ≤ (ws.getD i₀ (.const 0)).eval z (evalMRCGates z gs []))
            (by linarith : -qLineqX target x ≤ (ws.getD i₁ (.const 0)).eval z (evalMRCGates z gs []))
          linarith
        · let py : Int := intSum (List.finRange nB) (fun j => if y j then π (splitVarY nA nB nZ j) else 0)
          rcases le_or_gt py π₀ with hpy | hpy
          · have hpyQ : (py : ℚ) ≤ (π₀ : ℚ) := by exact_mod_cast hpy
            have h0 := h0B y hy; rw [qLineqY_addIntLin] at h0
            change 0 ≤ qLineqY target y + α * (py : ℚ) - (prevM z).getD i₀ 0 at h0
            have hmul : α * (py : ℚ) ≤ c₀ := mul_le_mul_of_nonneg_left hpyQ (le_of_lt hα)
            have := min_le_left ((prevM z).getD i₀ 0 - c₀) ((prevM z).getD i₁ 0 + c₁); linarith
          · have hpy1 : π₀ + 1 ≤ py := hpy
            have hpyQ : ((π₀ + 1 : Int) : ℚ) ≤ (py : ℚ) := by exact_mod_cast hpy1
            have h1 := h1B y hy; rw [qLineqY_addIntLin] at h1
            change 0 ≤ qLineqY target y + (-β) * (py : ℚ) - (prevM z).getD i₁ 0 at h1
            rw [neg_mul] at h1
            have hmul : c₁ ≤ β * (py : ℚ) := mul_le_mul_of_nonneg_left hpyQ (le_of_lt hβ)
            have := min_le_right ((prevM z).getD i₀ 0 - c₀) ((prevM z).getD i₁ 0 + c₁); linarith
        · rw [hZ0] at h0Z; rw [hZ1] at h1Z
          have hr0 : (target.addIntLin π α c₀).rhs = target.rhs + c₀ := rfl
          have hr1 : (target.addIntLin π (-β) (-c₁)).rhs = target.rhs - c₁ := by
            dsimp only [QLineq.addIntLin, c₁]; ring
          rw [hr0] at h0Z; rw [hr1] at h1Z
          have hc0 : min ((ws.getD i₀ (.const 0)).eval z (evalMRCGates z gs []))
              ((ws.getD i₁ (.const 0)).eval z (evalMRCGates z gs [])) -
              ((prevM z).getD i₀ 0 - c₀) ≤ qLineqZ target z - target.rhs := by
            have := min_le_left ((ws.getD i₀ (.const 0)).eval z (evalMRCGates z gs []))
              ((ws.getD i₁ (.const 0)).eval z (evalMRCGates z gs [])); linarith
          have hc1 : min ((ws.getD i₀ (.const 0)).eval z (evalMRCGates z gs []))
              ((ws.getD i₁ (.const 0)).eval z (evalMRCGates z gs [])) -
              ((prevM z).getD i₁ 0 + c₁) ≤ qLineqZ target z - target.rhs := by
            have := min_le_right ((ws.getD i₀ (.const 0)).eval z (evalMRCGates z gs []))
              ((ws.getD i₁ (.const 0)).eval z (evalMRCGates z gs [])); linarith
          rcases le_total ((prevM z).getD i₀ 0 - c₀) ((prevM z).getD i₁ 0 + c₁) with hm | hm
          · rw [min_eq_left hm]; exact hc0
          · rw [min_eq_right hm]; exact hc1

private theorem ls0SplitInterpSteps_inv {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (hposA : S.zPosOnlyInA) :
    ∀ (steps : List (LS0SplitDAGStep (nA + nB + nZ)))
      (prev : List (QLineq (nA + nB + nZ))) (gs : List (MRCGate nZ))
      (ws : List (MRCWire nZ)) (prevM : Assignment nZ → List ℚ),
      ls0SplitStepsValid S.toCNF prev steps = true →
      (∀ s ∈ steps, IsSplitLocalStep nA nB nZ s) →
      ws.length = prev.length →
      (∀ z, (prevM z).length = prev.length) →
      (∀ i, i < ws.length → (ws.getD i (.const 0)).valid gs.length = true) →
      (∀ i (hi : i < gs.length), gs[i].valid i = true) →
      (∀ z i, i < prev.length →
        let l := prev.getD i (.zero (nA + nB + nZ))
        let Lz := (ws.getD i (.const 0)).eval z (evalMRCGates z gs [])
        let Mz := (prevM z).getD i 0
        (∀ x, S.evalA x z = true → 0 ≤ qLineqX l x + Lz) ∧
        (∀ y, S.evalB y z = true → 0 ≤ qLineqY l y - Mz) ∧
        (Lz - Mz ≤ qLineqZ l z - l.rhs)) →
      let st' := ls0SplitInterpRun S (gs, ws) steps
      let lines' := ls0SplitRun prev steps
      let m' := fun z => ls0SplitMRun S z (prevM z) steps
      st'.1.length ≤ gs.length + max 2 (maxZLiterals S.clausesA) * steps.length ∧
      st'.2.length = lines'.length ∧
      (∀ z, (m' z).length = lines'.length) ∧
      (∀ i, i < st'.2.length → (st'.2.getD i (.const 0)).valid st'.1.length = true) ∧
      (∀ i (hi : i < st'.1.length), st'.1[i].valid i = true) ∧
      (∀ z i, i < lines'.length →
        let l := lines'.getD i (.zero (nA + nB + nZ))
        let Lz := (st'.2.getD i (.const 0)).eval z (evalMRCGates z st'.1 [])
        let Mz := (m' z).getD i 0
        (∀ x, S.evalA x z = true → 0 ≤ qLineqX l x + Lz) ∧
        (∀ y, S.evalB y z = true → 0 ≤ qLineqY l y - Mz) ∧
        (Lz - Mz ≤ qLineqZ l z - l.rhs)) := by
  intro steps
  induction steps with
  | nil =>
      intro prev gs ws prevM _ _ hlw hlm hw hg hinv
      exact ⟨by simp [ls0SplitInterpRun], hlw, hlm, hw, hg, hinv⟩
  | cons s ss ih =>
      intro prev gs ws prevM hval hloc hlw hlm hw hg hinv
      dsimp only [ls0SplitStepsValid] at hval
      rw [Bool.and_eq_true] at hval
      have hstep := ls0SplitStep_preserves_inv S hposA prev gs ws prevM s hval.1
        (hloc s List.mem_cons_self) hlw hlm hw hg hinv
      rcases hstep with ⟨hlw', hlm', hsz', hw', hg', hinv'⟩
      have hrec := ih (prev ++ [s.ineq prev]) (ls0SplitInterpStep S (gs, ws) s).1
        (ls0SplitInterpStep S (gs, ws) s).2
        (fun z => prevM z ++ [ls0SplitMStep S z (prevM z) s])
        hval.2 (fun t ht => hloc t (List.mem_cons_of_mem _ ht)) hlw' hlm' hw' hg' hinv'
      rcases hrec with ⟨hsz_rec, hlw_rec, hlm_rec, hw_rec, hg_rec, hinv_rec⟩
      refine ⟨?_, hlw_rec, hlm_rec, hw_rec, hg_rec, hinv_rec⟩
      dsimp only [ls0SplitInterpRun]
      have hm : max 2 (maxZLiterals S.clausesA) * (s :: ss).length =
          max 2 (maxZLiterals S.clausesA) + max 2 (maxZLiterals S.clausesA) * ss.length := by
        simp [List.length_cons, Nat.mul_add, Nat.add_comm]
      calc (ls0SplitInterpRun S (ls0SplitInterpStep S (gs, ws) s) ss).1.length
          ≤ (ls0SplitInterpStep S (gs, ws) s).1.length +
              max 2 (maxZLiterals S.clausesA) * ss.length := hsz_rec
        _ ≤ (gs.length + max 2 (maxZLiterals S.clausesA)) +
              max 2 (maxZLiterals S.clausesA) * ss.length := Nat.add_le_add_right hsz' _
        _ = gs.length + max 2 (maxZLiterals S.clausesA) * (s :: ss).length := by rw [hm]; omega

/-- **Pudlák (1999) + Dash (2002 / 2005 *MOR*) Positive-`Z` Split-Local `LS₀` + Split-Cut
Interpolation:** extracts an explicit `WellFormed` `MonotoneRealCircuit nZ` of size
`≤ max 2 (maxZLiterals S.clausesA) * π.size + 1` separating `Sat(A)` from `Sat(B)`. -/
theorem ls0Split_extracts_monotone_real_interpolant {nA nB nZ : Nat}
    (S : SplitCNF nA nB nZ) (hposA : S.zPosOnlyInA)
    (π : LS0SplitDAGProof S.toCNF) (hloc : IsSplitLocalProof S π) :
    let I := extractLS0SplitRealInterpolant S π
    I.WellFormed ∧
    I.size ≤ max 2 (maxZLiterals S.clausesA) * π.size + 1 ∧
    SeparatesMRC I
      (fun z => ∃ x : Assignment nA, S.evalA x z = true)
      (fun z => ∃ y : Assignment nB, S.evalB y z = true) := by
  have hinv := ls0SplitInterpSteps_inv S hposA π.steps [] [] [] (fun _ => [])
    π.valid hloc rfl (fun _ => rfl) (fun _ h => False.elim (Nat.not_lt_zero _ h))
    (fun _ hi => False.elim (Nat.not_lt_zero _ hi))
    (fun _ _ hi => False.elim (Nat.not_lt_zero _ hi))
  simp only [List.length_nil, Nat.zero_add] at hinv
  rcases hinv with ⟨hsz, hwl, _, hwfW, hwfG, hsound⟩
  let st := ls0SplitInterpRun S ([], []) π.steps
  let lines := ls0SplitRun [] π.steps
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlen_lines : lines.length = π.steps.length := by
    have hlen_fn : ∀ (prev : List (QLineq (nA + nB + nZ)))
        (ss : List (LS0SplitDAGStep (nA + nB + nZ))),
        (ls0SplitRun prev ss).length = prev.length + ss.length := by
      intro prev ss
      induction ss generalizing prev with
      | nil => simp [ls0SplitRun]
      | cons t ts ih => simp [ls0SplitRun, ih, List.length_append]; omega
    simpa using hlen_fn [] π.steps
  have hlast_lt : π.steps.length - 1 < lines.length := by omega
  have hlast_wlt : π.steps.length - 1 < st.2.length := by rw [hwl]; exact hlast_lt
  let lastLine := lines.getD (π.steps.length - 1) (.zero (nA + nB + nZ))
  let lastWire := st.2.getD (π.steps.length - 1) (.const 0)
  have hcontr := π.last_contra
  change lastLine.isContradiction = true at hcontr
  dsimp only [QLineq.isContradiction] at hcontr
  rw [Bool.and_eq_true, List.all_eq_true] at hcontr
  have hcoeffs_zero : ∀ v : Fin (nA + nB + nZ), lastLine.coeffs v = 0 := fun v =>
    decide_eq_true_eq.mp (hcontr.1 v (List.mem_finRange v))
  have hrhs_pos : 0 < lastLine.rhs := decide_eq_true_eq.mp hcontr.2
  have hlast_wire_val : lastWire.valid st.1.length = true := hwfW _ hlast_wlt
  let slope : ℚ := if 0 < lastLine.rhs then 1 / lastLine.rhs else 0
  have hslope_eq : slope = 1 / lastLine.rhs := by dsimp only [slope]; simp [hrhs_pos]
  have hslope_nn : 0 ≤ slope := by
    rw [hslope_eq]; exact div_nonneg zero_le_one (le_of_lt hrhs_pos)
  refine ⟨⟨?_, fun i hi => ?_⟩, ?_, ?_, ?_⟩
  · dsimp only [extractLS0SplitRealInterpolant, MRCWire.valid]; simp [List.length_append]
  · dsimp only [extractLS0SplitRealInterpolant] at hi ⊢
    rw [List.length_append, List.length_singleton] at hi
    change i < st.1.length + 1 at hi
    by_cases hlt : i < st.1.length
    · rw [List.getElem_append_left hlt]; exact hwfG i hlt
    · have heq : i = st.1.length := by omega
      subst heq
      rw [List.getElem_append_right (Nat.le_refl _)]
      dsimp only [st, lastWire, List.getD] at hlast_wire_val ⊢
      simpa [MRCGate.valid] using hlast_wire_val
  · dsimp only [extractLS0SplitRealInterpolant, MonotoneRealCircuit.size, LS0SplitDAGProof.size]
    rw [List.length_append, List.length_singleton]
    exact Nat.add_le_add_right hsz 1
  · intro z ⟨x, hx⟩
    have hlz := hsound z (π.steps.length - 1) hlast_lt
    have hX0 : qLineqX lastLine x = 0 := qLineqX_of_not_varX lastLine (fun i => hcoeffs_zero _) x
    have hA : 0 ≤ lastWire.eval z (evalMRCGates z st.1 []) := by
      have h1 := hlz.1 x hx; rw [hX0, zero_add] at h1; exact h1
    dsimp only [extractLS0SplitRealInterpolant, MonotoneRealCircuit.eval, MRCWire.eval]
    change 1 ≤ (evalMRCGates z (st.1 ++ [_]) []).getD st.1.length 0
    rw [evalMRCGates_snoc_getD]
    dsimp only [MRCGate.eval]
    change 1 ≤ slope * (lastWire.eval z (evalMRCGates z st.1 []) + lastLine.rhs)
    rw [hslope_eq, one_div, inv_mul_eq_div, le_div_iff₀ hrhs_pos]; linarith
  · intro z ⟨y, hy⟩
    have hlz := hsound z (π.steps.length - 1) hlast_lt
    have hY0 : qLineqY lastLine y = 0 := qLineqY_of_not_varY lastLine (fun j => hcoeffs_zero _) y
    have hZ0 : qLineqZ lastLine z = 0 := qLineqZ_of_not_varZ lastLine (fun k => hcoeffs_zero _) z
    have hM : (ls0SplitMRun S z [] π.steps).getD (π.steps.length - 1) 0 ≤ 0 := by
      have h1 := hlz.2.1 y hy; rw [hY0, zero_sub] at h1; linarith
    have hbal : lastWire.eval z (evalMRCGates z st.1 []) -
        (ls0SplitMRun S z [] π.steps).getD (π.steps.length - 1) 0 ≤ -lastLine.rhs := by
      have h2 := hlz.2.2; rw [hZ0, zero_sub] at h2; exact h2
    have hL : lastWire.eval z (evalMRCGates z st.1 []) + lastLine.rhs ≤ 0 := by linarith
    dsimp only [extractLS0SplitRealInterpolant, MonotoneRealCircuit.eval, MRCWire.eval]
    change (evalMRCGates z (st.1 ++ [_]) []).getD st.1.length 0 ≤ 0
    rw [evalMRCGates_snoc_getD]
    dsimp only [MRCGate.eval]
    change slope * (lastWire.eval z (evalMRCGates z st.1 []) + lastLine.rhs) ≤ 0
    exact mul_nonpos_of_nonneg_of_nonpos hslope_nn hL


/-! ## Section 3: Dual `zNegOnlyInB`, Partitioned UNSAT Certificates, & Split-Local `LS₊` -/

/-- Dual integer coefficient vector swapping private `X` and `Y` variable blocks while
preserving shared `Z` coordinates (`flipDualVar`). -/
def flipDualIntVec {nA nB nZ : Nat} (π : Fin (nA + nB + nZ) → Int) : Fin (nB + nA + nZ) → Int :=
  fun w => π (flipDualVar w)

/-- Dual rational linear inequality swapping private `X` and `Y` blocks and substituting
`z_k ↦ 1 - z'_k` on shared `Z` coordinates. -/
def flipDualQLineq {nA nB nZ : Nat} (l : QLineq (nA + nB + nZ)) : QLineq (nB + nA + nZ) where
  coeffs w :=
    let w' := flipDualVar w
    if isVarZ nA nB nZ w' then -(l.coeffs w') else l.coeffs w'
  rhs := l.rhs - qSum (List.finRange nZ) fun k => l.coeffs (splitVarZ nA nB nZ k)

private theorem qLineq_ext {n : Nat} {l₁ l₂ : QLineq n}
    (hc : ∀ v, l₁.coeffs v = l₂.coeffs v) (hr : l₁.rhs = l₂.rhs) : l₁ = l₂ := by
  cases l₁; cases l₂; congr 1; funext v; exact hc v

private theorem flipDualVar_invol_pair {nA nB nZ : Nat} (w : Fin (nA + nB + nZ)) :
    flipDualVar (nA := nB) (nB := nA) (nZ := nZ) (flipDualVar w) = w := by
  apply Fin.ext
  dsimp only [flipDualVar]
  by_cases h1 : w.val < nA
  · simp only [h1, ↓reduceDIte]
    have hn1 : ¬ (nB + w.val < nB) := by omega
    have hn2 : nB + w.val < nB + nA := by omega
    simp only [hn1, ↓reduceDIte, hn2]; omega
  · by_cases h2 : w.val < nA + nB
    · simp only [h1, ↓reduceDIte, h2]
      have hy : w.val - nA < nB := by omega
      simp only [hy, ↓reduceDIte]; omega
    · simp only [h1, ↓reduceDIte, h2]
      have hn1 : ¬ (w.val < nB) := by omega
      have hn2 : ¬ (w.val < nB + nA) := by omega
      simp only [hn1, ↓reduceDIte, hn2]

private theorem isVarZ_flipDualVar {nA nB nZ : Nat} (w : Fin (nB + nA + nZ)) :
    isVarZ nA nB nZ (flipDualVar w) = isVarZ nB nA nZ w := by
  dsimp only [isVarZ, flipDualVar]
  by_cases h1 : w.val < nB
  · have hn : ¬ (nA + w.val ≥ nA + nB) := by omega
    have hm : ¬ (w.val ≥ nB + nA) := by omega
    simp [h1, hn, hm]
  · by_cases h2 : w.val < nB + nA
    · have hn : ¬ (w.val - nB ≥ nA + nB) := by omega
      have hm : ¬ (w.val ≥ nB + nA) := by omega
      simp [h1, h2, hn, hm]
    · have ha : nA + nB ≤ w.val := by omega
      have hb : nB + nA ≤ w.val := by omega
      simp [h1, h2, ha, hb]

private theorem flipDualVar_splitVarZ {nA nB nZ : Nat} (k : Fin nZ) :
    flipDualVar (splitVarZ nB nA nZ k) = splitVarZ nA nB nZ k := by
  apply Fin.ext
  dsimp only [flipDualVar, splitVarZ]
  have h1 : ¬ (nB + nA + k.val < nB) := by omega
  have h2 : ¬ (nB + nA + k.val < nB + nA) := by omega
  simp only [h1, ↓reduceDIte, h2]
  omega

private theorem qSum_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → ℚ) :
    qSum xs (fun x => qSum ys (fun y => f x y)) =
      qSum ys (fun y => qSum xs (fun x => f x y)) := by
  induction xs with
  | nil => simp [qSum_zero_of_all]
  | cons x xs ih =>
      simp only [qSum_cons, ih, qSum_add]

private theorem qSum_map_list {α β : Type} (xs : List α) (f : α → β) (g : β → ℚ) :
    qSum (xs.map f) g = qSum xs (fun x => g (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, qSum_cons, ih]

private theorem intSum_map_list {α β : Type} (xs : List α) (f : α → β) (g : β → Int) :
    intSum (xs.map f) g = intSum xs (fun x => g (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, intSum_cons, ih]

private theorem intSum_add_list {α : Type} (xs : List α) (f g : α → Int) :
    intSum xs (fun x => f x + g x) = intSum xs f + intSum xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [intSum_cons, ih]; omega

private theorem qSum_finRange_z_splitVarZ {nA nB nZ : Nat} (v : Fin (nA + nB + nZ)) (val : ℚ) :
    qSum (List.finRange nZ) (fun k => if v == splitVarZ nA nB nZ k then val else 0) =
      if isVarZ nA nB nZ v then val else 0 := by
  by_cases hZ : isVarZ nA nB nZ v = true
  · simp only [hZ, ↓reduceIte]
    have hge : nA + nB ≤ v.val := by
      dsimp only [isVarZ] at hZ; exact decide_eq_true_eq.mp hZ
    let k₀ : Fin nZ := ⟨v.val - (nA + nB), by omega⟩
    have hmem : k₀ ∈ List.finRange nZ := List.mem_finRange k₀
    have hnd : (List.finRange nZ).Nodup := List.nodup_finRange nZ
    have heq : qSum (List.finRange nZ)
        (fun k => if v == splitVarZ nA nB nZ k then val else 0) =
        qSum (List.finRange nZ) (fun k => if k == k₀ then val else 0) := by
      refine qSum_congr fun k _ => ?_
      by_cases hk : k = k₀
      · subst hk
        have hv : v = splitVarZ nA nB nZ k₀ := by
          apply Fin.ext; dsimp only [splitVarZ, k₀]; omega
        simp [hv]
      · have hv : v ≠ splitVarZ nA nB nZ k := by
          intro hveq
          apply hk; apply Fin.ext
          have := congrArg Fin.val hveq
          dsimp only [splitVarZ] at this
          dsimp only [k₀]; omega
        have hbf : (v == splitVarZ nA nB nZ k) = false := beq_false_of_ne hv
        have hkf : (k == k₀) = false := beq_false_of_ne hk
        simp [hbf, hkf]
    rw [heq]; simp only [beq_iff_eq]; exact qSum_ite_eq_of_nodup hnd hmem val
  · simp only [hZ, Bool.false_eq_true, ↓reduceIte]
    refine qSum_zero_of_all fun k _ => ?_
    have hv : v ≠ splitVarZ nA nB nZ k := by
      intro hveq
      apply hZ
      dsimp only [isVarZ]; rw [decide_eq_true_eq]
      have := congrArg Fin.val hveq; dsimp only [splitVarZ] at this; omega
    simp [beq_false_of_ne hv]

private theorem flipDualQLineq_ofClause {nA nB nZ : Nat} (c : Clause (nA + nB + nZ)) :
    flipDualQLineq (QLineq.ofClause c) = QLineq.ofClause (flipDualClause c) := by
  refine qLineq_ext (fun w => ?_) ?_
  · dsimp only [flipDualQLineq, QLineq.ofClause, QLineq.ofCPLineq, clauseToCPLineq, flipDualClause]
    rw [intSum_map_list]
    have hL : (intSum c fun l => if (l.var == flipDualVar w) = true then
        if l.sign = true then (1 : Int) else -1 else 0 : ℚ) =
        qSum c (fun lt => if lt.var == flipDualVar w then
          (if lt.sign then (1 : ℚ) else -1) else 0) := by
      rw [← qSum_int_cast]; exact qSum_congr fun lt _ => by
        by_cases h1 : lt.var == flipDualVar w <;> cases lt.sign <;> simp [h1]
    have hR : (intSum c fun x => if ((flipDualLit x).var == w) = true then
        if (flipDualLit x).sign = true then (1 : Int) else -1 else 0 : ℚ) =
        qSum c (fun lt => if (flipDualLit lt).var == w then
          (if (flipDualLit lt).sign then (1 : ℚ) else -1) else 0) := by
      rw [← qSum_int_cast]; exact qSum_congr fun lt _ => by
        by_cases h1 : (flipDualLit lt).var == w <;> cases (flipDualLit lt).sign <;> simp [h1]
    rw [hL, hR]
    have hcongr : ∀ lt ∈ c,
        (if isVarZ nA nB nZ (flipDualVar w) then
          -(if lt.var == flipDualVar w then (if lt.sign then (1 : ℚ) else -1) else 0)
        else
          (if lt.var == flipDualVar w then (if lt.sign then (1 : ℚ) else -1) else 0)) =
        (if (flipDualLit lt).var == w then
          (if (flipDualLit lt).sign then (1 : ℚ) else -1) else 0) := by
      intro lt _
      by_cases hweq : lt.var = flipDualVar w
      · have hinv : flipDualVar (flipDualVar w) = w :=
          flipDualVar_invol_pair (nA := nB) (nB := nA) (nZ := nZ) w
        dsimp only [flipDualLit]
        simp only [hweq, hinv, beq_self_eq_true, ↓reduceIte]
        cases lt.sign <;> by_cases hz : isVarZ nA nB nZ (flipDualVar w) = true <;> simp [hz]
      · have hne' : (flipDualLit lt).var ≠ w := by
          intro h
          apply hweq
          dsimp only [flipDualLit] at h
          have h2 := congrArg (flipDualVar (nA := nB) (nB := nA) (nZ := nZ)) h
          simpa [flipDualVar_invol_pair] using h2
        simp [beq_false_of_ne hweq, beq_false_of_ne hne']
    split_ifs with hzw
    · rw [← neg_one_mul, ← qSum_mul_left]
      refine qSum_congr fun lt hlt => ?_
      have h1 := hcongr lt hlt
      simp only [hzw, ↓reduceIte] at h1
      rw [neg_one_mul]; exact h1
    · refine qSum_congr fun lt hlt => ?_
      have h1 := hcongr lt hlt
      simpa [hzw] using h1
  · dsimp only [flipDualQLineq, QLineq.ofClause, QLineq.ofCPLineq, clauseToCPLineq, flipDualClause]
    rw [intSum_map_list]
    push_cast
    have hL1 : (intSum c fun l => if l.sign = true then (0 : Int) else 1 : ℚ) =
        qSum c (fun lt => if !lt.sign then (1 : ℚ) else 0) := by
      rw [← qSum_int_cast]; exact qSum_congr fun lt _ => by cases lt.sign <;> simp
    have hR1 : (intSum c fun x => if (flipDualLit x).sign = true then (0 : Int) else 1 : ℚ) =
        qSum c (fun lt => if !(flipDualLit lt).sign then (1 : ℚ) else 0) := by
      rw [← qSum_int_cast]; exact qSum_congr fun lt _ => by cases (flipDualLit lt).sign <;> simp
    have hL2 : qSum (List.finRange nZ) (fun k => ((intSum c fun l =>
        if (l.var == splitVarZ nA nB nZ k) = true then
          if l.sign = true then (1 : Int) else -1 else 0 : Int) : ℚ)) =
        qSum (List.finRange nZ) (fun k => qSum c (fun lt =>
          if lt.var == splitVarZ nA nB nZ k then (if lt.sign then (1 : ℚ) else -1) else 0)) := by
      refine qSum_congr fun k _ => ?_
      rw [← qSum_int_cast]
      exact qSum_congr fun lt _ => by
        by_cases h1 : lt.var == splitVarZ nA nB nZ k <;> cases lt.sign <;> simp [h1]
    rw [hL1, hR1, hL2]
    have hsw : qSum (List.finRange nZ) (fun k =>
        qSum c (fun lt => if lt.var == splitVarZ nA nB nZ k then
          (if lt.sign then (1 : ℚ) else -1) else 0)) =
        qSum c (fun lt => if isVarZ nA nB nZ lt.var then
          (if lt.sign then (1 : ℚ) else -1) else 0) := by
      rw [qSum_swap]
      exact qSum_congr fun lt _ => qSum_finRange_z_splitVarZ lt.var _
    rw [hsw]
    suffices h : qSum c (fun lt => if !lt.sign then (1 : ℚ) else 0) +
        qSum c (fun lt => if isVarZ nA nB nZ lt.var then
          (if lt.sign then (1 : ℚ) else -1) else 0) =
        qSum c (fun lt => if !(flipDualLit lt).sign then (1 : ℚ) else 0) by
      linarith
    rw [← qSum_add]
    refine qSum_congr fun lt _ => ?_
    dsimp only [flipDualLit]
    by_cases hs : lt.sign = true <;> by_cases hZ : isVarZ nA nB nZ lt.var = true <;>
      simp [hs, hZ]

private theorem flipDualQLineq_add {nA nB nZ : Nat} (l₁ l₂ : QLineq (nA + nB + nZ)) :
    flipDualQLineq (l₁.add l₂) = (flipDualQLineq l₁).add (flipDualQLineq l₂) := by
  refine qLineq_ext (fun w => ?_) ?_
  · dsimp only [flipDualQLineq, QLineq.add]
    split_ifs <;> ring
  · dsimp only [flipDualQLineq, QLineq.add]
    rw [qSum_add]; ring

private theorem flipDualQLineq_scale {nA nB nZ : Nat} (c : ℚ) (l : QLineq (nA + nB + nZ)) :
    flipDualQLineq (l.scale c) = (flipDualQLineq l).scale c := by
  refine qLineq_ext (fun w => ?_) ?_
  · dsimp only [flipDualQLineq, QLineq.scale]
    split_ifs <;> ring
  · dsimp only [flipDualQLineq, QLineq.scale]
    rw [qSum_mul_left]; ring

private theorem flipDualQLineq_one {nA nB nZ : Nat} :
    flipDualQLineq (.one (nA + nB + nZ)) = .one (nB + nA + nZ) := by
  refine qLineq_ext (fun w => ?_) ?_
  · dsimp only [flipDualQLineq, QLineq.one]; split_ifs <;> rfl
  · dsimp only [flipDualQLineq, QLineq.one]
    rw [qSum_zero_of_all (fun _ _ => rfl), sub_zero]

private theorem qSum_finRange_splitVarZ_eq {nA nB nZ : Nat} (v : Fin (nA + nB + nZ)) (val : ℚ) :
    qSum (List.finRange nZ) (fun k => if splitVarZ nA nB nZ k = v then val else 0) =
      if isVarZ nA nB nZ v then val else 0 := by
  have hcongr : qSum (List.finRange nZ) (fun k => if splitVarZ nA nB nZ k = v then val else 0) =
      qSum (List.finRange nZ) (fun k => if v == splitVarZ nA nB nZ k then val else 0) :=
    qSum_congr fun k _ => by
      by_cases h : splitVarZ nA nB nZ k = v
      · simp only [h, beq_self_eq_true, ↓reduceIte]
      · have hne : v ≠ splitVarZ nA nB nZ k := fun hh => h hh.symm
        have hbeq : (v == splitVarZ nA nB nZ k) = false := beq_false_of_ne hne
        simp only [h, hbeq, Bool.false_eq_true, ↓reduceIte]
  rw [hcongr, qSum_finRange_z_splitVarZ]

private theorem flipDualQLineq_varNonneg {nA nB nZ : Nat} (v : Fin (nA + nB + nZ)) :
    flipDualQLineq (QLineq.varNonneg v) =
      if isVarZ nA nB nZ v then
        QLineq.varUpper (flipDualVar v)
      else QLineq.varNonneg (flipDualVar v) := by
  split_ifs with hZ
  · refine qLineq_ext (fun w => ?_) ?_
    · dsimp only [flipDualQLineq, QLineq.varNonneg, QLineq.varUpper]
      by_cases hweq : flipDualVar w = v
      · have hweq' : w = flipDualVar v := by rw [← hweq, flipDualVar_invol_pair]
        subst hweq'
        simp only [flipDualVar_invol_pair, hZ, ↓reduceIte]
      · have hne' : w ≠ flipDualVar v := fun h => hweq (by rw [h, flipDualVar_invol_pair])
        simp only [hweq, hne', ↓reduceIte]
        split_ifs <;> norm_num
    · dsimp only [flipDualQLineq, QLineq.varNonneg, QLineq.varUpper]
      rw [qSum_finRange_splitVarZ_eq]; simp only [hZ, ↓reduceIte]; ring
  · refine qLineq_ext (fun w => ?_) ?_
    · dsimp only [flipDualQLineq, QLineq.varNonneg]
      by_cases hweq : flipDualVar w = v
      · have hweq' : w = flipDualVar v := by rw [← hweq, flipDualVar_invol_pair]
        subst hweq'
        simp only [flipDualVar_invol_pair, hZ, Bool.false_eq_true, ↓reduceIte]
      · have hne' : w ≠ flipDualVar v := fun h => hweq (by rw [h, flipDualVar_invol_pair])
        simp only [hweq, hne', ↓reduceIte]
        split_ifs <;> norm_num
    · dsimp only [flipDualQLineq, QLineq.varNonneg]
      rw [qSum_finRange_splitVarZ_eq]; simp only [hZ, Bool.false_eq_true, ↓reduceIte, sub_zero]

private theorem flipDualQLineq_varUpper {nA nB nZ : Nat} (v : Fin (nA + nB + nZ)) :
    flipDualQLineq (QLineq.varUpper v) =
      if isVarZ nA nB nZ v then
        QLineq.varNonneg (flipDualVar v)
      else QLineq.varUpper (flipDualVar v) := by
  split_ifs with hZ
  · refine qLineq_ext (fun w => ?_) ?_
    · dsimp only [flipDualQLineq, QLineq.varUpper, QLineq.varNonneg]
      by_cases hweq : flipDualVar w = v
      · have hweq' : w = flipDualVar v := by rw [← hweq, flipDualVar_invol_pair]
        subst hweq'
        simp only [flipDualVar_invol_pair, hZ, ↓reduceIte]; ring
      · have hne' : w ≠ flipDualVar v := fun h => hweq (by rw [h, flipDualVar_invol_pair])
        simp only [hweq, hne', ↓reduceIte]
        split_ifs <;> norm_num
    · dsimp only [flipDualQLineq, QLineq.varUpper, QLineq.varNonneg]
      rw [qSum_finRange_splitVarZ_eq]; simp only [hZ, ↓reduceIte]; ring
  · refine qLineq_ext (fun w => ?_) ?_
    · dsimp only [flipDualQLineq, QLineq.varUpper]
      by_cases hweq : flipDualVar w = v
      · have hweq' : w = flipDualVar v := by rw [← hweq, flipDualVar_invol_pair]
        subst hweq'
        simp only [flipDualVar_invol_pair, hZ, Bool.false_eq_true, ↓reduceIte]
      · have hne' : w ≠ flipDualVar v := fun h => hweq (by rw [h, flipDualVar_invol_pair])
        simp only [hweq, hne', ↓reduceIte]
        split_ifs <;> norm_num
    · dsimp only [flipDualQLineq, QLineq.varUpper]
      rw [qSum_finRange_splitVarZ_eq]; simp only [hZ, Bool.false_eq_true, ↓reduceIte, sub_zero]

private theorem flipDualQLineq_isIntMultiple {nA nB nZ d : Nat} {l : QLineq (nA + nB + nZ)}
    (hm : l.isIntMultiple d = true) : (flipDualQLineq l).isIntMultiple d = true := by
  dsimp only [QLineq.isIntMultiple] at hm ⊢
  rw [Bool.and_eq_true, List.all_eq_true] at hm ⊢
  refine ⟨hm.1, fun w _ => ?_⟩
  rw [decide_eq_true_eq]
  have hw := decide_eq_true_eq.mp (hm.2 (flipDualVar w) (List.mem_finRange _))
  dsimp only [flipDualQLineq]
  split_ifs
  · let m : Int := ⌊l.coeffs (flipDualVar w) / (d : ℚ)⌋
    have hm_eq : -(l.coeffs (flipDualVar w)) / (d : ℚ) = ((-m : Int) : ℚ) := by
      have hdiv : -(l.coeffs (flipDualVar w)) / (d : ℚ) = -(l.coeffs (flipDualVar w) / (d : ℚ)) := by ring
      rw [hdiv, ← hw]; push_cast; ring
    rw [hm_eq, Int.floor_intCast]
  · exact hw

private theorem flipDualQLineq_cgDiv {nA nB nZ d : Nat} {l : QLineq (nA + nB + nZ)}
    (hm : l.isIntMultiple d = true) :
    flipDualQLineq (l.cgDiv d) = (flipDualQLineq l).cgDiv d := by
  have hd : 0 < d := by
    dsimp only [QLineq.isIntMultiple] at hm
    rw [Bool.and_eq_true] at hm
    exact decide_eq_true_eq.mp hm.1
  have hdiv_mem : ∀ v : Fin (nA + nB + nZ),
      ((⌊l.coeffs v / (d : ℚ)⌋ : Int) : ℚ) = l.coeffs v / (d : ℚ) := by
    intro v
    dsimp only [QLineq.isIntMultiple] at hm
    rw [Bool.and_eq_true, List.all_eq_true] at hm
    exact decide_eq_true_eq.mp (hm.2 v (List.mem_finRange v))
  have hne : (d : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hd
  refine qLineq_ext (fun w => ?_) ?_
  · dsimp only [flipDualQLineq, QLineq.cgDiv]
    split_ifs with hZ
    · let m : Int := ⌊l.coeffs (flipDualVar w) / (d : ℚ)⌋
      have hm_eq : -(l.coeffs (flipDualVar w)) / (d : ℚ) = ((-m : Int) : ℚ) := by
        have hdiv : -(l.coeffs (flipDualVar w)) / (d : ℚ) = -(l.coeffs (flipDualVar w) / (d : ℚ)) := by ring
        rw [hdiv, ← hdiv_mem (flipDualVar w)]; push_cast; ring
      rw [hm_eq, Int.floor_intCast]
      dsimp only [m]; push_cast; ring
    · rfl
  · dsimp only [flipDualQLineq, QLineq.cgDiv]
    let sumZ : Int := intSum (List.finRange nZ) (fun k => ⌊l.coeffs (splitVarZ nA nB nZ k) / (d : ℚ)⌋)
    have hZ_cast : qSum (List.finRange nZ)
        (fun k => ((⌊l.coeffs (splitVarZ nA nB nZ k) / (d : ℚ)⌋ : Int) : ℚ)) = (sumZ : ℚ) := by
      dsimp only [sumZ]; exact qSum_int_cast (List.finRange nZ) _
    have hZ_orig : qSum (List.finRange nZ) (fun k => l.coeffs (splitVarZ nA nB nZ k)) =
        (sumZ : ℚ) * (d : ℚ) := by
      have hc : qSum (List.finRange nZ) (fun k => l.coeffs (splitVarZ nA nB nZ k)) =
          qSum (List.finRange nZ) (fun k => (d : ℚ) * (l.coeffs (splitVarZ nA nB nZ k) / (d : ℚ))) := by
        refine qSum_congr fun k _ => by field_simp [hne]
      rw [hc, qSum_mul_left]
      have hc2 : qSum (List.finRange nZ) (fun k => l.coeffs (splitVarZ nA nB nZ k) / (d : ℚ)) =
          (sumZ : ℚ) := by
        rw [← hZ_cast]
        exact qSum_congr fun k _ => (hdiv_mem (splitVarZ nA nB nZ k)).symm
      rw [hc2]; ring
    rw [hZ_cast, hZ_orig]
    have hdiv_rhs : (l.rhs - (sumZ : ℚ) * (d : ℚ)) / (d : ℚ) = l.rhs / (d : ℚ) - (sumZ : ℚ) := by
      field_simp [hne]
    rw [hdiv_rhs]
    have hceil_eq : ⌈l.rhs / (d : ℚ) - (sumZ : ℚ)⌉ = ⌈l.rhs / (d : ℚ)⌉ - sumZ := by
      refine Int.le_antisymm (Int.ceil_le.mpr ?_) ?_
      · have := Int.le_ceil (l.rhs / (d : ℚ)); push_cast; linarith
      · have hle : ⌈l.rhs / (d : ℚ)⌉ ≤ ⌈l.rhs / (d : ℚ) - (sumZ : ℚ)⌉ + sumZ := by
          refine Int.ceil_le.mpr ?_
          have := Int.le_ceil (l.rhs / (d : ℚ) - (sumZ : ℚ))
          push_cast; linarith
        omega
    rw [hceil_eq]; push_cast; ring

private theorem flipDualQLineq_addVarTerm {nA nB nZ : Nat}
    {v : Fin (nA + nB + nZ)} (hv : v.val < nA + nB) (c r : ℚ) (l : QLineq (nA + nB + nZ)) :
    flipDualQLineq (l.addVarTerm v c r) =
      (flipDualQLineq l).addVarTerm (flipDualVar v) c r := by
  refine qLineq_ext (fun w => ?_) ?_
  · dsimp only [flipDualQLineq, QLineq.addVarTerm]
    by_cases hweq : flipDualVar w = v
    · have hnotZ : isVarZ nA nB nZ v = false := by
        dsimp only [isVarZ]; exact decide_eq_false (by omega)
      have hweq' : w = flipDualVar v := by rw [← hweq, flipDualVar_invol_pair]
      subst hweq'
      simp only [flipDualVar_invol_pair, hnotZ, Bool.false_eq_true, ↓reduceIte]
    · have hne' : w ≠ flipDualVar v := fun h => hweq (by rw [h, flipDualVar_invol_pair])
      simp only [hweq, hne', ↓reduceIte]
      split_ifs <;> ring
  · dsimp only [flipDualQLineq, QLineq.addVarTerm]
    have hZ : qSum (List.finRange nZ)
        (fun k => l.coeffs (splitVarZ nA nB nZ k) +
          if splitVarZ nA nB nZ k = v then c else 0) =
        qSum (List.finRange nZ) (fun k => l.coeffs (splitVarZ nA nB nZ k)) := by
      refine qSum_congr fun k _ => ?_
      have hne : splitVarZ nA nB nZ k ≠ v := by
        intro heq; have := congrArg Fin.val heq; dsimp only [splitVarZ] at this; omega
      simp [hne]
    rw [hZ]; ring

private theorem flipDualQLineq_addVarTerm_z {nA nB nZ : Nat}
    {v : Fin (nA + nB + nZ)} (hv : nA + nB ≤ v.val) (c r : ℚ) (l : QLineq (nA + nB + nZ)) :
    flipDualQLineq (l.addVarTerm v c r) =
      (flipDualQLineq l).addVarTerm (flipDualVar v) (-c) (r - c) := by
  have hisZ : isVarZ nA nB nZ v = true := by
    dsimp only [isVarZ]; exact decide_eq_true_eq.mpr hv
  refine qLineq_ext (fun w => ?_) ?_
  · dsimp only [flipDualQLineq, QLineq.addVarTerm]
    by_cases hweq : flipDualVar w = v
    · have hweq' : w = flipDualVar v := by rw [← hweq, flipDualVar_invol_pair]
      subst hweq'
      simp only [flipDualVar_invol_pair, hisZ, ↓reduceIte]; ring
    · have hne' : w ≠ flipDualVar v := fun h => hweq (by rw [h, flipDualVar_invol_pair])
      simp only [hweq, hne', ↓reduceIte]
      split_ifs <;> ring
  · dsimp only [flipDualQLineq, QLineq.addVarTerm]
    rw [qSum_add, qSum_finRange_splitVarZ_eq v c, hisZ]
    simp only [↓reduceIte]; ring

private theorem flipDualQLineq_addIntLin {nA nB nZ : Nat}
    {π : Fin (nA + nB + nZ) → Int} (hz : ∀ k : Fin nZ, π (splitVarZ nA nB nZ k) = 0)
    (c r : ℚ) (l : QLineq (nA + nB + nZ)) :
    flipDualQLineq (l.addIntLin π c r) =
      (flipDualQLineq l).addIntLin (flipDualIntVec π) c r := by
  refine qLineq_ext (fun w => ?_) ?_
  · dsimp only [flipDualQLineq, QLineq.addIntLin, flipDualIntVec]
    split_ifs with hZ
    · obtain ⟨k, hk⟩ : ∃ k : Fin nZ, splitVarZ nA nB nZ k = flipDualVar w := by
        have hk0 : nA + nB ≤ (flipDualVar w).val := by
          dsimp only [isVarZ] at hZ; exact decide_eq_true_eq.mp hZ
        refine ⟨⟨(flipDualVar w).val - (nA + nB), by omega⟩, ?_⟩
        apply Fin.ext; dsimp only [splitVarZ]; omega
      have hpz : π (flipDualVar w) = 0 := by rw [← hk]; exact hz k
      simp [hpz]
    · ring
  · dsimp only [flipDualQLineq, QLineq.addIntLin]
    have hZ : qSum (List.finRange nZ)
        (fun k => l.coeffs (splitVarZ nA nB nZ k) + c * (π (splitVarZ nA nB nZ k) : ℚ)) =
        qSum (List.finRange nZ) (fun k => l.coeffs (splitVarZ nA nB nZ k)) := by
      refine qSum_congr fun k _ => by simp [hz k]
    rw [hZ]; ring

private theorem flipDualQLineq_isContradiction {nA nB nZ : Nat} (l : QLineq (nA + nB + nZ))
    (hc : l.isContradiction = true) : (flipDualQLineq l).isContradiction = true := by
  dsimp only [QLineq.isContradiction] at hc ⊢
  rw [Bool.and_eq_true, List.all_eq_true] at hc ⊢
  have hzero : ∀ v, l.coeffs v = 0 := fun v => decide_eq_true_eq.mp (hc.1 v (List.mem_finRange v))
  refine ⟨fun w _ => decide_eq_true_eq.mpr ?_, decide_eq_true_eq.mpr ?_⟩
  · dsimp only [flipDualQLineq]; simp [hzero]
  · dsimp only [flipDualQLineq]
    rw [qSum_zero_of_all (fun k _ => hzero _), sub_zero]
    exact decide_eq_true_eq.mp hc.2

/-- Translate one split-local `LS0SplitDAGStep` from `S` (`nA + nB + nZ`) to
`flipDualSplitCNF S` (`nB + nA + nZ`). -/
def ls0SplitDualStep {nA nB nZ : Nat} :
    LS0SplitDAGStep (nA + nB + nZ) → LS0SplitDAGStep (nB + nA + nZ)
  | .axiomClause c => .axiomClause (flipDualClause c)
  | .axiomNonneg v =>
      if isVarZ nA nB nZ v then .axiomUpper (flipDualVar v) else .axiomNonneg (flipDualVar v)
  | .axiomUpper v =>
      if isVarZ nA nB nZ v then .axiomNonneg (flipDualVar v) else .axiomUpper (flipDualVar v)
  | .axiomOne => .axiomOne
  | .add i j => .add i j
  | .scale c i => .scale c i
  | .cgDiv d i => .cgDiv d i
  | .branchVar v i₀ i₁ α β target =>
      if isVarZ nA nB nZ v then
        .branchVar (flipDualVar v) i₁ i₀ β α (flipDualQLineq target)
      else
        .branchVar (flipDualVar v) i₀ i₁ α β (flipDualQLineq target)
  | .splitCut π π₀ i₀ i₁ α β target =>
      .splitCut (flipDualIntVec π) π₀ i₀ i₁ α β (flipDualQLineq target)

private theorem isSplitLocalStep_dual {nA nB nZ : Nat} {s : LS0SplitDAGStep (nA + nB + nZ)}
    (hs : IsSplitLocalStep nA nB nZ s) :
    IsSplitLocalStep nB nA nZ (ls0SplitDualStep s) := by
  cases s with
  | axiomClause _ | axiomOne | add _ _ | scale _ _ | cgDiv _ _ => trivial
  | axiomNonneg v => dsimp only [ls0SplitDualStep]; split_ifs <;> trivial
  | axiomUpper v => dsimp only [ls0SplitDualStep]; split_ifs <;> trivial
  | branchVar v i₀ i₁ α β target =>
      dsimp only [ls0SplitDualStep]; split_ifs <;> trivial
  | splitCut π π₀ i₀ i₁ α β target =>
      dsimp only [ls0SplitDualStep, IsSplitLocalStep]
      rcases hs with hX | hY
      · right; intro w hw
        dsimp only [flipDualIntVec]
        apply hX
        dsimp only [flipDualVar] at hw ⊢
        split_ifs at hw ⊢ <;> dsimp only at hw ⊢ <;> omega
      · left; intro w hw
        dsimp only [flipDualIntVec]
        apply hY
        dsimp only [flipDualVar] at hw ⊢
        split_ifs at hw ⊢ <;> dsimp only at hw ⊢ <;> omega

private theorem ls0SplitDualSteps_inv {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) :
    ∀ (ss : List (LS0SplitDAGStep (nA + nB + nZ))) (prev : List (QLineq (nA + nB + nZ))),
      ls0SplitStepsValid S.toCNF prev ss = true →
      (∀ s ∈ ss, IsSplitLocalStep nA nB nZ s) →
      ls0SplitStepsValid (flipDualSplitCNF S).toCNF (prev.map flipDualQLineq)
          (ss.map ls0SplitDualStep) = true ∧
        ls0SplitRun (prev.map flipDualQLineq) (ss.map ls0SplitDualStep) =
          (ls0SplitRun prev ss).map flipDualQLineq := by
  intro ss
  induction ss with
  | nil => intro prev _ _; exact ⟨rfl, rfl⟩
  | cons s ss ih =>
      intro prev hval hloc
      dsimp only [ls0SplitStepsValid] at hval
      rw [Bool.and_eq_true] at hval
      have hs_loc := hloc s List.mem_cons_self
      have hs_val' : (ls0SplitDualStep s).isValid (flipDualSplitCNF S).toCNF
          (prev.map flipDualQLineq) = true := by
        cases s with
        | axiomClause c =>
            dsimp only [LS0SplitDAGStep.isValid, ls0SplitDualStep] at hval ⊢
            have hc := decide_eq_true_eq.mp hval.1
            apply decide_eq_true_eq.mpr
            dsimp only [SplitCNF.toCNF, flipDualSplitCNF] at hc ⊢
            rw [List.mem_append] at hc ⊢
            rcases hc with hA | hB
            · right; exact List.mem_map.mpr ⟨c, hA, rfl⟩
            · left; exact List.mem_map.mpr ⟨c, hB, rfl⟩
        | axiomNonneg v => dsimp only [ls0SplitDualStep]; split_ifs <;> rfl
        | axiomUpper v => dsimp only [ls0SplitDualStep]; split_ifs <;> rfl
        | axiomOne => rfl
        | add i j =>
            dsimp only [LS0SplitDAGStep.isValid, ls0SplitDualStep] at hval ⊢
            simpa [List.length_map] using hval.1
        | scale c i =>
            dsimp only [LS0SplitDAGStep.isValid, ls0SplitDualStep] at hval ⊢
            simpa [List.length_map] using hval.1
        | cgDiv d i =>
            dsimp only [LS0SplitDAGStep.isValid, ls0SplitDualStep] at hval ⊢
            have h1 := hval.1; rw [Bool.and_eq_true] at h1
            have hi := decide_eq_true_eq.mp h1.1
            rw [Bool.and_eq_true, decide_eq_true_eq]
            refine ⟨by simp [hi], ?_⟩
            have hget : (prev.map flipDualQLineq).getD i (.zero (nB + nA + nZ)) =
                flipDualQLineq (prev.getD i (.zero (nA + nB + nZ))) := by
              simp [List.getD, hi]
            rw [hget]
            exact flipDualQLineq_isIntMultiple h1.2
        | branchVar v i₀ i₁ α β target =>
            dsimp only [LS0SplitDAGStep.isValid] at hval
            simp only [Bool.and_eq_true, decide_eq_true_eq, QLineq.beq_iff] at hval
            rcases hval.1 with ⟨⟨⟨⟨⟨hi0, hi1⟩, hα⟩, hβ⟩, h0⟩, h1⟩
            have hg0 : (prev.map flipDualQLineq).getD i₀ (.zero (nB + nA + nZ)) =
                flipDualQLineq (prev.getD i₀ (.zero (nA + nB + nZ))) := by simp [List.getD, hi0]
            have hg1 : (prev.map flipDualQLineq).getD i₁ (.zero (nB + nA + nZ)) =
                flipDualQLineq (prev.getD i₁ (.zero (nA + nB + nZ))) := by simp [List.getD, hi1]
            dsimp only [ls0SplitDualStep]
            cases hZ : isVarZ nA nB nZ v with
            | true =>
                simp only [↓reduceIte, LS0SplitDAGStep.isValid, Bool.and_eq_true,
                  decide_eq_true_eq, QLineq.beq_iff]
                have hvZ : nA + nB ≤ v.val := by
                  dsimp only [isVarZ] at hZ; exact decide_eq_true_eq.mp hZ
                refine ⟨⟨⟨⟨⟨by simp [hi1], by simp [hi0]⟩, hβ⟩, hα⟩, ?_⟩, ?_⟩
                · rw [hg1, h1]
                  simpa using flipDualQLineq_addVarTerm_z hvZ (-β) (-β) target
                · rw [hg0, h0]
                  simpa using flipDualQLineq_addVarTerm_z hvZ α 0 target
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, LS0SplitDAGStep.isValid,
                  Bool.and_eq_true, decide_eq_true_eq, QLineq.beq_iff]
                have hvXY : v.val < nA + nB := by
                  dsimp only [isVarZ] at hZ
                  exact Nat.lt_of_not_ge (decide_eq_false_iff_not.mp hZ)
                refine ⟨⟨⟨⟨⟨by simp [hi0], by simp [hi1]⟩, hα⟩, hβ⟩, ?_⟩, ?_⟩
                · rw [hg0, h0]; exact flipDualQLineq_addVarTerm hvXY α 0 target
                · rw [hg1, h1]; exact flipDualQLineq_addVarTerm hvXY (-β) (-β) target
        | splitCut π π₀ i₀ i₁ α β target =>
            dsimp only [LS0SplitDAGStep.isValid, ls0SplitDualStep] at hval ⊢
            simp only [Bool.and_eq_true, decide_eq_true_eq, QLineq.beq_iff] at hval ⊢
            rcases hval.1 with ⟨⟨⟨⟨⟨hi0, hi1⟩, hα⟩, hβ⟩, h0⟩, h1⟩
            have hz : ∀ k : Fin nZ, π (splitVarZ nA nB nZ k) = 0 := by
              rcases hs_loc with hX | hY
              · exact (intVecLocalX_yz_zero hX).2
              · exact (intVecLocalY_xz_zero hY).2
            have hg0 : (prev.map flipDualQLineq).getD i₀ (.zero (nB + nA + nZ)) =
                flipDualQLineq (prev.getD i₀ (.zero (nA + nB + nZ))) := by simp [List.getD, hi0]
            have hg1 : (prev.map flipDualQLineq).getD i₁ (.zero (nB + nA + nZ)) =
                flipDualQLineq (prev.getD i₁ (.zero (nA + nB + nZ))) := by simp [List.getD, hi1]
            refine ⟨⟨⟨⟨⟨by simp [hi0], by simp [hi1]⟩, hα⟩, hβ⟩, ?_⟩, ?_⟩
            · rw [hg0, h0]; exact flipDualQLineq_addIntLin hz α (α * (π₀ : ℚ)) target
            · rw [hg1, h1]; exact flipDualQLineq_addIntLin hz (-β) (-β * ((π₀ + 1 : Int) : ℚ)) target
      have hineq : (ls0SplitDualStep s).ineq (prev.map flipDualQLineq) =
          flipDualQLineq (s.ineq prev) := by
        cases s with
        | axiomClause c => exact (flipDualQLineq_ofClause c).symm
        | axiomNonneg v =>
            dsimp only [LS0SplitDAGStep.ineq, ls0SplitDualStep]
            rw [flipDualQLineq_varNonneg]; split_ifs <;> rfl
        | axiomUpper v =>
            dsimp only [LS0SplitDAGStep.ineq, ls0SplitDualStep]
            rw [flipDualQLineq_varUpper]; split_ifs <;> rfl
        | axiomOne => exact flipDualQLineq_one.symm
        | add i j =>
            dsimp only [LS0SplitDAGStep.ineq, ls0SplitDualStep]
            dsimp only [LS0SplitDAGStep.isValid] at hval
            rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hval
            rcases hval.1 with ⟨hi, hj⟩
            have hgi : (prev.map flipDualQLineq).getD i (.zero (nB + nA + nZ)) =
                flipDualQLineq (prev.getD i (.zero (nA + nB + nZ))) := by simp [List.getD, hi]
            have hgj : (prev.map flipDualQLineq).getD j (.zero (nB + nA + nZ)) =
                flipDualQLineq (prev.getD j (.zero (nA + nB + nZ))) := by simp [List.getD, hj]
            rw [hgi, hgj, flipDualQLineq_add]
        | scale c i =>
            dsimp only [LS0SplitDAGStep.ineq, ls0SplitDualStep]
            dsimp only [LS0SplitDAGStep.isValid] at hval
            rw [Bool.and_eq_true, decide_eq_true_eq] at hval
            have hi := hval.1.1
            have hgi : (prev.map flipDualQLineq).getD i (.zero (nB + nA + nZ)) =
                flipDualQLineq (prev.getD i (.zero (nA + nB + nZ))) := by simp [List.getD, hi]
            rw [hgi, flipDualQLineq_scale]
        | cgDiv d i =>
            dsimp only [LS0SplitDAGStep.ineq, ls0SplitDualStep]
            dsimp only [LS0SplitDAGStep.isValid] at hval
            have h1 := hval.1; rw [Bool.and_eq_true] at h1
            have hi := decide_eq_true_eq.mp h1.1
            have hgi : (prev.map flipDualQLineq).getD i (.zero (nB + nA + nZ)) =
                flipDualQLineq (prev.getD i (.zero (nA + nB + nZ))) := by simp [List.getD, hi]
            rw [hgi, flipDualQLineq_cgDiv h1.2]
        | branchVar v _ _ _ _ _ => dsimp only [ls0SplitDualStep]; split_ifs <;> rfl
        | splitCut _ _ _ _ _ _ _ => rfl
      have ih_rec := ih (prev ++ [s.ineq prev]) hval.2 (fun t ht => hloc t (List.mem_cons_of_mem _ ht))
      rw [List.map_cons]
      dsimp only [ls0SplitStepsValid, ls0SplitRun]
      rw [Bool.and_eq_true]
      have hmap : prev.map flipDualQLineq ++ [(ls0SplitDualStep s).ineq (prev.map flipDualQLineq)] =
          (prev ++ [s.ineq prev]).map flipDualQLineq := by
        rw [hineq, List.map_append, List.map_singleton]
      rw [hmap]
      exact ⟨⟨hs_val', ih_rec.1⟩, ih_rec.2⟩

/-- Dual translation of a split-local `LS0SplitDAGProof` on `S` to a split-local
`LS0SplitDAGProof` on `flipDualSplitCNF S` of identical size. -/
def flipDualLS0SplitProof {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (π : LS0SplitDAGProof S.toCNF) (hloc : IsSplitLocalProof S π) :
    LS0SplitDAGProof (flipDualSplitCNF S).toCNF :=
  have hinv := ls0SplitDualSteps_inv S π.steps [] π.valid hloc
  { steps := π.steps.map ls0SplitDualStep
    valid := hinv.1
    nonempty := by simp [π.nonempty]
    last_contra := by
      have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
      have hlen : (ls0SplitRun ([] : List (QLineq (nA + nB + nZ))) π.steps).length = π.steps.length := by
        have hlen_fn : ∀ (p : List (QLineq (nA + nB + nZ))) ss,
            (ls0SplitRun p ss).length = p.length + ss.length := by
          intro p ss
          induction ss generalizing p with
          | nil => simp [ls0SplitRun]
          | cons t ts ih => simp [ls0SplitRun, ih, List.length_append]; omega
        simpa using hlen_fn [] π.steps
      rw [List.length_map]
      change ((ls0SplitRun (([] : List (QLineq (nA + nB + nZ))).map flipDualQLineq)
        (π.steps.map ls0SplitDualStep)).getD (π.steps.length - 1) (.zero (nB + nA + nZ))).isContradiction = true
      rw [hinv.2]
      have hlt : π.steps.length - 1 < (ls0SplitRun [] π.steps).length := by omega
      have hget : ((ls0SplitRun ([] : List (QLineq (nA + nB + nZ))) π.steps).map flipDualQLineq).getD
          (π.steps.length - 1) (.zero (nB + nA + nZ)) =
          flipDualQLineq ((ls0SplitRun [] π.steps).getD (π.steps.length - 1) (.zero (nA + nB + nZ))) := by
        simp [List.getD, hlt]
      rw [hget]
      exact flipDualQLineq_isContradiction _ π.last_contra }

private theorem zVarsOfClause_flipDual_length {nA nB nZ : Nat} (c : Clause (nA + nB + nZ)) :
    (zVarsOfClause (nA := nB) (nB := nA) (nZ := nZ) (flipDualClause c)).length =
      (zVarsOfClause (nA := nA) (nB := nB) (nZ := nZ) c).length := by
  induction c with
  | nil => rfl
  | cons lt ls ih =>
      dsimp only [flipDualClause]; rw [List.map_cons]
      dsimp only [zVarsOfClause]
      have hiff : nB + nA ≤ (flipDualLit lt).var.val ↔ nA + nB ≤ lt.var.val := by
        dsimp only [flipDualLit, flipDualVar]; split_ifs <;> dsimp only <;> omega
      dsimp only [flipDualClause] at ih
      by_cases h1 : nA + nB ≤ lt.var.val
      · have h2 : nB + nA ≤ (flipDualLit lt).var.val := hiff.mpr h1
        simp only [h1, h2, ↓reduceDIte, List.length_cons]; omega
      · have h2 : ¬ (nB + nA ≤ (flipDualLit lt).var.val) := fun h => h1 (hiff.mp h)
        simp only [h1, h2, ↓reduceDIte]; exact ih

private theorem maxZLiterals_flipDualSplitCNF {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) :
    maxZLiterals (flipDualSplitCNF S).clausesA = maxZLiterals S.clausesB := by
  dsimp only [flipDualSplitCNF, maxZLiterals]
  suffices h : ∀ (cs : CNF (nA + nB + nZ)) (init : Nat),
      (cs.map flipDualClause).foldl
        (fun m c => max m (zVarsOfClause (nA := nB) (nB := nA) (nZ := nZ) c).length) init =
      cs.foldl (fun m c => max m (zVarsOfClause (nA := nA) (nB := nB) (nZ := nZ) c).length) init from
    h S.clausesB 0
  intro cs
  induction cs with
  | nil => intro init; rfl
  | cons c cs ih =>
      intro init
      simp only [List.map_cons, List.foldl_cons, zVarsOfClause_flipDual_length]
      exact ih _

/-- **Pudlák (1999) & Dash (2002 / 2005 *MOR*; 2010 *ORL*) Symmetric Split-Local `LS₀` + Split-Cut
Feasible Interpolation (`[propext, Quot.sound]`):**
Every split-local `LS0SplitDAGProof` (including every unrestricted `PureLS0DAGProof`, which may
branch freely on `X`, `Y`, and shared `Z` variables) on a split CNF satisfying
`S.zPosOnlyInA ∨ SplitCNF.zNegOnlyInB S` yields a fan-in-`2` `AllBinaryMRC` `WellFormed`
`MonotoneRealCircuit nZ` interpolant of size
`≤ max 2 (max (maxZLiterals S.clausesA) (maxZLiterals S.clausesB)) * π.size + 1`. -/
theorem ls0SplitDAG_to_monotone_real_interpolant {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (hmono : S.zPosOnlyInA ∨ SplitCNF.zNegOnlyInB S)
    (π : LS0SplitDAGProof S.toCNF) (hloc : IsSplitLocalProof S π) :
    ∃ I : MonotoneRealCircuit nZ,
      I.WellFormed ∧
      AllBinaryMRC I ∧
      I.size ≤ max 2 (max (maxZLiterals S.clausesA) (maxZLiterals S.clausesB)) * π.size + 1 ∧
      SeparatesMRC I
        (fun z => ∃ x : Assignment nA, S.evalA x z = true)
        (fun z => ∃ y : Assignment nB, S.evalB y z = true) := by
  rcases hmono with hposA | hnegB
  · obtain ⟨hwf, hsz, hsep⟩ := ls0Split_extracts_monotone_real_interpolant S hposA π hloc
    let I0 := extractLS0SplitRealInterpolant S π
    have hnorm := normalizeToBinaryMRC_spec I0
    refine ⟨normalizeToBinaryMRC I0, hnorm.2.2.1 hwf, hnorm.2.1, ?_, ?_⟩
    · rw [hnorm.1]
      have hm : max 2 (maxZLiterals S.clausesA) ≤
          max 2 (max (maxZLiterals S.clausesA) (maxZLiterals S.clausesB)) :=
        max_le_max_left 2 (le_max_left _ _)
      exact le_trans hsz (Nat.add_le_add_right (Nat.mul_le_mul_right _ hm) 1)
    · refine ⟨fun z hz => ?_, fun z hz => ?_⟩
      · rw [hnorm.2.2.2 z]; exact hsep.1 z hz
      · rw [hnorm.2.2.2 z]; exact hsep.2 z hz
  · let S' := flipDualSplitCNF S
    have hposA' : S'.zPosOnlyInA := flipDualSplitCNF_zPosOnlyInA hnegB
    let π' := flipDualLS0SplitProof S π hloc
    have hloc' : IsSplitLocalProof S' π' := by
      intro s hs
      obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hs
      exact isSplitLocalStep_dual (hloc s₀ hs₀)
    obtain ⟨hwf', hsz', hsep'⟩ := ls0Split_extracts_monotone_real_interpolant S' hposA' π' hloc'
    let I0' := extractLS0SplitRealInterpolant S' π'
    let I1 := normalizeToBinaryMRC I0'
    have hnorm := normalizeToBinaryMRC_spec I0'
    let I := dualMRC I1
    have hdual := dualMRC_spec I1
    have hwf1 : I1.WellFormed := hnorm.2.2.1 hwf'
    refine ⟨I, hdual.2.1 hwf1, hdual.2.2.1 hnorm.2.1, ?_, ?_⟩
    · rw [hdual.1, hnorm.1]
      have hπ : π'.size = π.size := List.length_map _
      have hmaxA' : maxZLiterals S'.clausesA = maxZLiterals S.clausesB :=
        maxZLiterals_flipDualSplitCNF S
      rw [hmaxA', hπ] at hsz'
      have hm : max 2 (maxZLiterals S.clausesB) ≤
          max 2 (max (maxZLiterals S.clausesA) (maxZLiterals S.clausesB)) :=
        max_le_max_left 2 (le_max_right _ _)
      exact le_trans hsz' (Nat.add_le_add_right (Nat.mul_le_mul_right _ hm) 1)
    · refine ⟨fun z ⟨x, hx⟩ => ?_, fun z ⟨y, hy⟩ => ?_⟩
      · rw [hdual.2.2.2 hwf1 z, hnorm.2.2.2 (flipAssign z)]
        have hB' : S'.evalB x (flipAssign z) = true := by
          dsimp only [S']; rw [flipDualSplitCNF_evalB]; exact hx
        have hle := hsep'.2 (flipAssign z) ⟨x, hB'⟩
        change I0'.eval (flipAssign z) ≤ 0 at hle
        linarith
      · rw [hdual.2.2.2 hwf1 z, hnorm.2.2.2 (flipAssign z)]
        have hA' : S'.evalA y (flipAssign z) = true := by
          dsimp only [S']; rw [flipDualSplitCNF_evalA]; exact hy
        have hge := hsep'.1 (flipAssign z) ⟨y, hA'⟩
        change 1 ≤ I0'.eval (flipAssign z) at hge
        linarith

/-- **Unconditional Pure `LS₀` (`N₀`) DAG Monotone Real Feasible Interpolation
(`pureLS0DAG_to_monotone_real_interpolant`, `[propext, Quot.sound]`):**
Every unrestricted `PureLS0DAGProof S.toCNF` (branching freely on `X`, `Y`, and shared `Z`
variables) on a split CNF with `S.zPosOnlyInA ∨ SplitCNF.zNegOnlyInB S` yields a fan-in-`2`
`AllBinaryMRC` `WellFormed` `MonotoneRealCircuit nZ` interpolant of size
`≤ max 2 (max (maxZLiterals S.clausesA) (maxZLiterals S.clausesB)) * π.size + 1`. -/
theorem pureLS0DAG_to_monotone_real_interpolant {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (hmono : S.zPosOnlyInA ∨ SplitCNF.zNegOnlyInB S) (π : PureLS0DAGProof S.toCNF) :
    ∃ I : MonotoneRealCircuit nZ,
      I.WellFormed ∧
      AllBinaryMRC I ∧
      I.size ≤ max 2 (max (maxZLiterals S.clausesA) (maxZLiterals S.clausesB)) * π.size + 1 ∧
      SeparatesMRC I
        (fun z => ∃ x : Assignment nA, S.evalA x z = true)
        (fun z => ∃ y : Assignment nB, S.evalB y z = true) :=
  ls0SplitDAG_to_monotone_real_interpolant S hmono π.toLS0SplitDAGProof
    (pureLS0DAG_isSplitLocal S π)

/-! ### Subsection 3.2: Partitioned `X₀, X₁`-Unsatisfiability Certificates from `LS0SplitDAGProof` -/

/-- Embed an integer vector on `n₀ + n₁` variables (`X₀ ⊔ X₁`) into `n₁ + n₀ + m` (`X₁ ⊔ X₀ ⊔ Z`)
along `embedSplitVar` (`X₁ ↦ X`, `X₀ ↦ Y`, `0` on `Z`). -/
def embedSplitIntVec {n₀ n₁ m : Nat} (π : Fin (n₀ + n₁) → Int) : Fin (n₁ + n₀ + m) → Int :=
  fun w =>
    if h1 : w.val < n₁ then π (rightVar ⟨w.val, h1⟩)
    else if h2 : w.val < n₁ + n₀ then π (leftVar ⟨w.val - n₁, by omega⟩)
    else 0

/-- Embed a rational linear inequality `l : QLineq (n₀ + n₁)` into `QLineq (n₁ + n₀ + m)` along
`embedSplitVar` (`X₁ ↦ X`, `X₀ ↦ Y`, zero on `Z`). -/
def embedQLineq {n₀ n₁ m : Nat} (l : QLineq (n₀ + n₁)) : QLineq (n₁ + n₀ + m) where
  coeffs w :=
    if h1 : w.val < n₁ then l.coeffs (rightVar ⟨w.val, h1⟩)
    else if h2 : w.val < n₁ + n₀ then l.coeffs (leftVar ⟨w.val - n₁, by omega⟩)
    else 0
  rhs := l.rhs

/-- Non-split locality predicate on `n₀ + n₁` variables: every general integer `splitCut`
vector is supported strictly within `X₀` or strictly within `X₁` (`branchVar`, `cgDiv`, `add`,
`scale`, and all axioms are unconditionally allowed). -/
def IsNonSplitLocalStep (n₀ n₁ : Nat) : LS0SplitDAGStep (n₀ + n₁) → Prop
  | .splitCut π _ _ _ _ _ _ =>
      (∀ w : Fin (n₀ + n₁), n₀ ≤ w.val → π w = 0) ∨
      (∀ w : Fin (n₀ + n₁), w.val < n₀ → π w = 0)
  | _ => True

/-- Proof-level predicate that every step of `π : LS0SplitDAGProof cnf` satisfies
`IsNonSplitLocalStep n₀ n₁`. Every `PureLS0DAGProof` satisfies this automatically. -/
def IsNonSplitLocalProof {n₀ n₁ : Nat} {cnf : CNF (n₀ + n₁)}
    (π : LS0SplitDAGProof cnf) : Prop :=
  ∀ s ∈ π.steps, IsNonSplitLocalStep n₀ n₁ s

/-- Every `PureLS0DAGProof` satisfies `IsNonSplitLocalProof` unconditionally. -/
theorem pureLS0DAG_isNonSplitLocal {n₀ n₁ : Nat} {cnf : CNF (n₀ + n₁)}
    (π : PureLS0DAGProof cnf) : IsNonSplitLocalProof (n₀ := n₀) (n₁ := n₁) π.toLS0SplitDAGProof := by
  intro s hs
  have hp := List.all_eq_true.mp π.pure_ls0 s hs
  cases s with
  | splitCut _ _ _ _ _ _ _ => simp [LS0SplitDAGStep.isPureLS0] at hp
  | _ => trivial

private theorem embedQLineq_add {n₀ n₁ m : Nat} (l₁ l₂ : QLineq (n₀ + n₁)) :
    embedQLineq (m := m) (l₁.add l₂) = (embedQLineq l₁).add (embedQLineq l₂) := by
  refine qLineq_ext (fun w => ?_) rfl
  dsimp only [embedQLineq, QLineq.add]; split_ifs <;> ring

private theorem embedQLineq_scale {n₀ n₁ m : Nat} (c : ℚ) (l : QLineq (n₀ + n₁)) :
    embedQLineq (m := m) (l.scale c) = (embedQLineq l).scale c := by
  refine qLineq_ext (fun w => ?_) rfl
  dsimp only [embedQLineq, QLineq.scale]; split_ifs <;> ring

private theorem embedQLineq_one {n₀ n₁ m : Nat} :
    embedQLineq (n₀ := n₀) (n₁ := n₁) (m := m) (.one (n₀ + n₁)) = .one (n₁ + n₀ + m) := by
  refine qLineq_ext (fun w => ?_) rfl
  dsimp only [embedQLineq, QLineq.one]; split_ifs <;> rfl

private theorem embedQLineq_varNonneg {n₀ n₁ m : Nat} (v : Fin (n₀ + n₁)) :
    embedQLineq (m := m) (QLineq.varNonneg v) = QLineq.varNonneg (embedSplitVar v) := by
  refine qLineq_ext (fun w => ?_) rfl
  dsimp only [embedQLineq, QLineq.varNonneg, embedSplitVar]
  by_cases h1 : w.val < n₁ <;> by_cases hv : v.val < n₀
  · simp only [h1, hv, ↓reduceDIte]
    have hne1 : rightVar ⟨w.val, h1⟩ ≠ v := by
      intro h; have := congrArg Fin.val h; dsimp only [rightVar] at this; omega
    have hne2 : w ≠ splitVarY n₁ n₀ m ⟨v.val, hv⟩ := by
      intro h; have := congrArg Fin.val h; dsimp only [splitVarY] at this; omega
    simp [hne1, hne2]
  · simp only [h1, hv, ↓reduceDIte]
    have hiff : rightVar ⟨w.val, h1⟩ = v ↔ w = splitVarX n₁ n₀ m ⟨v.val - n₀, by omega⟩ := by
      simp only [Fin.ext_iff, rightVar, splitVarX]; omega
    simp only [hiff]
  · by_cases h2 : w.val < n₁ + n₀
    · simp only [h1, h2, hv, ↓reduceDIte]
      have hiff : leftVar ⟨w.val - n₁, by omega⟩ = v ↔ w = splitVarY n₁ n₀ m ⟨v.val, hv⟩ := by
        simp only [Fin.ext_iff, leftVar, splitVarY]; omega
      simp only [hiff]
    · have hne : w ≠ splitVarY n₁ n₀ m ⟨v.val, hv⟩ := by
        intro h; have := congrArg Fin.val h; dsimp only [splitVarY] at this; omega
      simp [h1, h2, hv, hne]
  · by_cases h2 : w.val < n₁ + n₀
    · simp only [h1, h2, hv, ↓reduceDIte]
      have hne1 : leftVar ⟨w.val - n₁, by omega⟩ ≠ v := by
        intro h; have := congrArg Fin.val h; dsimp only [leftVar] at this; omega
      have hne2 : w ≠ splitVarX n₁ n₀ m ⟨v.val - n₀, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp only [splitVarX] at this; omega
      simp [hne1, hne2]
    · have hne : w ≠ splitVarX n₁ n₀ m ⟨v.val - n₀, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp only [splitVarX] at this; omega
      simp [h1, h2, hv, hne]

private theorem embedQLineq_varUpper {n₀ n₁ m : Nat} (v : Fin (n₀ + n₁)) :
    embedQLineq (m := m) (QLineq.varUpper v) = QLineq.varUpper (embedSplitVar v) := by
  refine qLineq_ext (fun w => ?_) rfl
  have hv := congrArg (fun q : QLineq (n₁ + n₀ + m) => q.coeffs w)
    (embedQLineq_varNonneg (m := m) v)
  dsimp only [embedQLineq, QLineq.varNonneg, QLineq.varUpper] at hv ⊢
  split_ifs at hv ⊢ <;> linarith

private theorem embedQLineq_isIntMultiple {n₀ n₁ m d : Nat} {l : QLineq (n₀ + n₁)}
    (hm : l.isIntMultiple d = true) : (embedQLineq (m := m) l).isIntMultiple d = true := by
  dsimp only [QLineq.isIntMultiple] at hm ⊢
  rw [Bool.and_eq_true, List.all_eq_true] at hm ⊢
  refine ⟨hm.1, fun w _ => ?_⟩
  rw [decide_eq_true_eq]
  dsimp only [embedQLineq]
  split_ifs with h1 h2
  · exact decide_eq_true_eq.mp (hm.2 (rightVar ⟨w.val, h1⟩) (List.mem_finRange _))
  · exact decide_eq_true_eq.mp (hm.2 (leftVar ⟨w.val - n₁, by omega⟩) (List.mem_finRange _))
  · simp

private theorem embedQLineq_cgDiv {n₀ n₁ m d : Nat} (l : QLineq (n₀ + n₁)) :
    embedQLineq (m := m) (l.cgDiv d) = (embedQLineq (m := m) l).cgDiv d := by
  refine qLineq_ext (fun w => ?_) rfl
  dsimp only [embedQLineq, QLineq.cgDiv]
  split_ifs <;> simp

private theorem embedQLineq_addVarTerm {n₀ n₁ m : Nat}
    (v : Fin (n₀ + n₁)) (c r : ℚ) (l : QLineq (n₀ + n₁)) :
    embedQLineq (m := m) (l.addVarTerm v c r) =
      (embedQLineq (m := m) l).addVarTerm (embedSplitVar v) c r := by
  refine qLineq_ext (fun w => ?_) rfl
  have hv := congrArg (fun q : QLineq (n₁ + n₀ + m) => q.coeffs w)
    (embedQLineq_varNonneg (m := m) v)
  dsimp only [embedQLineq, QLineq.varNonneg, QLineq.addVarTerm] at hv ⊢
  split_ifs at hv ⊢ <;> linarith

private theorem embedQLineq_addIntLin {n₀ n₁ m : Nat}
    (π : Fin (n₀ + n₁) → Int) (c r : ℚ) (l : QLineq (n₀ + n₁)) :
    embedQLineq (m := m) (l.addIntLin π c r) =
      (embedQLineq (m := m) l).addIntLin (embedSplitIntVec π) c r := by
  refine qLineq_ext (fun w => ?_) rfl
  dsimp only [embedQLineq, QLineq.addIntLin, embedSplitIntVec]
  split_ifs <;> ring

private theorem embedQLineq_isContradiction {n₀ n₁ m : Nat} (l : QLineq (n₀ + n₁))
    (hc : l.isContradiction = true) : (embedQLineq (m := m) l).isContradiction = true := by
  dsimp only [QLineq.isContradiction] at hc ⊢
  rw [Bool.and_eq_true, List.all_eq_true] at hc ⊢
  have hzero : ∀ v, l.coeffs v = 0 := fun v => decide_eq_true_eq.mp (hc.1 v (List.mem_finRange v))
  refine ⟨fun w _ => decide_eq_true_eq.mpr ?_, hc.2⟩
  dsimp only [embedQLineq]; split_ifs <;> simp [hzero]

private theorem intSum_append_list {α : Type} (xs ys : List α) (f : α → Int) :
    intSum (xs ++ ys) f = intSum xs f + intSum ys f := by
  induction xs with
  | nil => simp [intSum]
  | cons x xs ih => simp only [List.cons_append, intSum_cons, ih]; omega

private theorem clausePart0_add_clausePart1_neg {n₀ n₁ : Nat} (c : Clause (n₀ + n₁)) :
    intSum (clausePart0 c) (fun l => if l.sign then 0 else 1) +
      intSum (clausePart1 c) (fun l => if l.sign then 0 else 1) =
      intSum c (fun l => if l.sign then 0 else 1) := by
  induction c with
  | nil => rfl
  | cons lt ls ih =>
      dsimp only [clausePart0, clausePart1]
      by_cases h : lt.var.val < n₀
      · simp only [h, ↓reduceDIte, intSum_cons] at ih ⊢; omega
      · simp only [h, ↓reduceDIte, intSum_cons] at ih ⊢; omega

private theorem clausePart_coeff_split {n₀ n₁ m : Nat} (c : Clause (n₀ + n₁))
    (w : Fin (n₁ + n₀ + m)) :
    intSum (clausePart1 c) (fun l =>
        if (splitVarX n₁ n₀ m l.var == w) = true then if l.sign then 1 else -1 else 0) +
      intSum (clausePart0 c) (fun l =>
        if (splitVarY n₁ n₀ m l.var == w) = true then if l.sign then 1 else -1 else 0) =
      if h1 : w.val < n₁ then
        intSum c (fun l => if (l.var == rightVar ⟨w.val, h1⟩) = true then
          if l.sign then 1 else -1 else 0)
      else if h2 : w.val < n₁ + n₀ then
        intSum c (fun l => if (l.var == leftVar ⟨w.val - n₁, by omega⟩) = true then
          if l.sign then 1 else -1 else 0)
      else 0 := by
  by_cases h1 : w.val < n₁
  · simp only [h1, ↓reduceDIte]
    induction c with
    | nil => rfl
    | cons lt ls ih =>
        dsimp only [clausePart0, clausePart1]
        by_cases h : lt.var.val < n₀
        · have hne1 : splitVarY n₁ n₀ m ⟨lt.var.val, h⟩ ≠ w := by
            intro heq; have := congrArg Fin.val heq; dsimp only [splitVarY] at this; omega
          have hne2 : lt.var ≠ rightVar ⟨w.val, h1⟩ := by
            intro heq; have := congrArg Fin.val heq; dsimp only [rightVar] at this; omega
          simp only [h, ↓reduceDIte, intSum_cons, beq_false_of_ne hne1, beq_false_of_ne hne2,
            Bool.false_eq_true, ↓reduceIte]
          omega
        · have hiff : splitVarX n₁ n₀ m ⟨lt.var.val - n₀, by omega⟩ = w ↔
              lt.var = rightVar ⟨w.val, h1⟩ := by
            simp only [Fin.ext_iff, splitVarX, rightVar]; omega
          simp only [h, ↓reduceDIte, intSum_cons]
          by_cases heq : splitVarX n₁ n₀ m ⟨lt.var.val - n₀, by omega⟩ = w
          · have heq' := hiff.mp heq
            simp only [beq_iff_eq.mpr heq, beq_iff_eq.mpr heq', ↓reduceIte]; omega
          · have hne' : lt.var ≠ rightVar ⟨w.val, h1⟩ := fun hq => heq (hiff.mpr hq)
            simp only [beq_false_of_ne heq, beq_false_of_ne hne', Bool.false_eq_true, ↓reduceIte]
            omega
  · by_cases h2 : w.val < n₁ + n₀
    · simp only [h1, h2, ↓reduceDIte]
      induction c with
      | nil => rfl
      | cons lt ls ih =>
          dsimp only [clausePart0, clausePart1]
          by_cases h : lt.var.val < n₀
          · have hiff : splitVarY n₁ n₀ m ⟨lt.var.val, h⟩ = w ↔
                lt.var = leftVar ⟨w.val - n₁, by omega⟩ := by
              simp only [Fin.ext_iff, splitVarY, leftVar]; omega
            simp only [h, ↓reduceDIte, intSum_cons]
            by_cases heq : splitVarY n₁ n₀ m ⟨lt.var.val, h⟩ = w
            · have heq' := hiff.mp heq
              simp only [beq_iff_eq.mpr heq, beq_iff_eq.mpr heq', ↓reduceIte]; omega
            · have hne' : lt.var ≠ leftVar ⟨w.val - n₁, by omega⟩ := fun hq => heq (hiff.mpr hq)
              simp only [beq_false_of_ne heq, beq_false_of_ne hne', Bool.false_eq_true, ↓reduceIte]
              omega
          · have hne1 : splitVarX n₁ n₀ m ⟨lt.var.val - n₀, by omega⟩ ≠ w := by
              intro heq; have := congrArg Fin.val heq; dsimp only [splitVarX] at this; omega
            have hne2 : lt.var ≠ leftVar ⟨w.val - n₁, by omega⟩ := by
              intro heq; have := congrArg Fin.val heq; dsimp only [leftVar] at this; omega
            simp only [h, ↓reduceDIte, intSum_cons, beq_false_of_ne hne1, beq_false_of_ne hne2,
              Bool.false_eq_true, ↓reduceIte]
            omega
    · simp only [h1, h2, ↓reduceDIte]
      induction c with
      | nil => rfl
      | cons lt ls ih =>
          dsimp only [clausePart0, clausePart1]
          by_cases h : lt.var.val < n₀
          · have hne1 : splitVarY n₁ n₀ m ⟨lt.var.val, h⟩ ≠ w := by
              intro heq; have := congrArg Fin.val heq; dsimp only [splitVarY] at this; omega
            simp only [h, ↓reduceDIte, intSum_cons, beq_false_of_ne hne1,
              Bool.false_eq_true, ↓reduceIte]
            omega
          · have hne1 : splitVarX n₁ n₀ m ⟨lt.var.val - n₀, by omega⟩ ≠ w := by
              intro heq; have := congrArg Fin.val heq; dsimp only [splitVarX] at this; omega
            simp only [h, ↓reduceDIte, intSum_cons, beq_false_of_ne hne1,
              Bool.false_eq_true, ↓reduceIte]
            omega

private theorem qLineq_bridge_sum {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁)) (idx : Fin cnf.length) :
    (QLineq.ofClause (bridgeAClause idx (cnf[idx.val]'idx.isLt))).add
        (QLineq.ofClause (bridgeBClause idx (cnf[idx.val]'idx.isLt))) =
      embedQLineq (QLineq.ofClause (cnf[idx.val]'idx.isLt)) := by
  let c := cnf[idx.val]'idx.isLt
  refine qLineq_ext (fun w => ?_) ?_
  · dsimp only [QLineq.add, embedQLineq, QLineq.ofClause, QLineq.ofCPLineq,
      clauseToCPLineq, bridgeAClause, bridgeBClause]
    rw [intSum_append_list, intSum_append_list, intSum_map_list, intSum_map_list]
    simp only [intSum_cons, intSum_nil, add_zero]
    have hsp := clausePart_coeff_split (m := cnf.length) c w
    dsimp only [c] at hsp
    have hspQ : ((intSum (clausePart1 c) (fun l =>
          if (splitVarX n₁ n₀ cnf.length l.var == w) = true then
            if l.sign then 1 else -1 else 0) +
        intSum (clausePart0 c) (fun l =>
          if (splitVarY n₁ n₀ cnf.length l.var == w) = true then
            if l.sign then 1 else -1 else 0) : Int) : ℚ) =
        ((if h1 : w.val < n₁ then
          intSum c (fun l => if (l.var == rightVar ⟨w.val, h1⟩) = true then
            if l.sign then 1 else -1 else 0)
        else if h2 : w.val < n₁ + n₀ then
          intSum c (fun l => if (l.var == leftVar ⟨w.val - n₁, by omega⟩) = true then
            if l.sign then 1 else -1 else 0)
        else 0 : Int) : ℚ) := by exact_mod_cast hsp
    by_cases hz : (splitVarZ n₁ n₀ cnf.length idx == w) = true
    · by_cases h1 : w.val < n₁
      · simp only [hz, h1, ↓reduceIte, ↓reduceDIte] at hspQ ⊢; push_cast at hspQ ⊢; linarith
      · by_cases h2 : w.val < n₁ + n₀
        · simp only [hz, h1, h2, ↓reduceIte, ↓reduceDIte] at hspQ ⊢; push_cast at hspQ ⊢; linarith
        · simp only [hz, h1, h2, ↓reduceIte, ↓reduceDIte] at hspQ ⊢; push_cast at hspQ ⊢; linarith
    · by_cases h1 : w.val < n₁
      · simp only [hz, h1, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte] at hspQ ⊢
        push_cast at hspQ ⊢; linarith
      · by_cases h2 : w.val < n₁ + n₀
        · simp only [hz, h1, h2, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte] at hspQ ⊢
          push_cast at hspQ ⊢; linarith
        · simp only [hz, h1, h2, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte] at hspQ ⊢
          push_cast at hspQ ⊢; linarith
  · dsimp only [QLineq.add, embedQLineq, QLineq.ofClause, QLineq.ofCPLineq,
      clauseToCPLineq, bridgeAClause, bridgeBClause]
    rw [intSum_append_list, intSum_append_list, intSum_map_list, intSum_map_list]
    simp only [intSum_cons, intSum_nil]
    have hi : ((intSum (clausePart0 c) (fun l => if l.sign then 0 else 1) +
        intSum (clausePart1 c) (fun l => if l.sign then 0 else 1) : Int) : ℚ) =
        ((intSum c (fun l => if l.sign then 0 else 1) : Int) : ℚ) := by
      exact_mod_cast clausePart0_add_clausePart1_neg c
    push_cast at hi ⊢; linarith

private theorem ls0SplitRun_length_local {n : Nat} :
    ∀ (prev : List (QLineq n)) (ss : List (LS0SplitDAGStep n)),
      (ls0SplitRun prev ss).length = prev.length + ss.length
  | _, [] => by simp [ls0SplitRun]
  | prev, s :: ss => by
      rw [ls0SplitRun, ls0SplitRun_length_local, List.length_append, List.length_singleton,
        List.length_cons]
      omega

private theorem ls0SplitRun_append_local {n : Nat} :
    ∀ (prev : List (QLineq n)) (s₁ s₂ : List (LS0SplitDAGStep n)),
      ls0SplitRun prev (s₁ ++ s₂) = ls0SplitRun (ls0SplitRun prev s₁) s₂
  | _, [], _ => rfl
  | prev, s :: ss, s₂ => ls0SplitRun_append_local (prev ++ [s.ineq prev]) ss s₂

private theorem ls0SplitStepsValid_append_local {n : Nat} (cnf : CNF n) :
    ∀ (prev : List (QLineq n)) (s₁ s₂ : List (LS0SplitDAGStep n)),
      ls0SplitStepsValid cnf prev (s₁ ++ s₂) =
        (ls0SplitStepsValid cnf prev s₁ && ls0SplitStepsValid cnf (ls0SplitRun prev s₁) s₂)
  | prev, [], s₂ => by simp [ls0SplitStepsValid, ls0SplitRun]
  | prev, s :: ss, s₂ => by
      simp only [List.cons_append, ls0SplitStepsValid, ls0SplitRun,
        ls0SplitStepsValid_append_local, Bool.and_assoc]

private theorem ls0SplitRun_prefix_getD_local {n : Nat} :
    ∀ (ss : List (LS0SplitDAGStep n)) (prev : List (QLineq n)) {i : Nat},
      i < prev.length →
      (ls0SplitRun prev ss).getD i (.zero n) = prev.getD i (.zero n)
  | [], prev, _, _ => rfl
  | s :: ss, prev, i, hi => by
      have hi1 : i < (prev ++ [s.ineq prev]).length := by simp only [List.length_append]; omega
      rw [ls0SplitRun, ls0SplitRun_prefix_getD_local ss (prev ++ [s.ineq prev]) hi1]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private def findClauseIdx? {n : Nat} (c : Clause n) : List (Clause n) → Option Nat
  | [] => none
  | d :: ds => if d = c then some 0 else (findClauseIdx? c ds).map (· + 1)

private theorem findClauseIdx_of_mem {n : Nat} {c : Clause n} :
    ∀ {cs : List (Clause n)}, c ∈ cs →
      ∃ idx : Nat, findClauseIdx? c cs = some idx ∧
        ∃ hlt : idx < cs.length, cs[idx]'hlt = c
  | [], h => absurd h List.not_mem_nil
  | d :: ds, h => by
      dsimp only [findClauseIdx?]
      by_cases heq : d = c
      · subst heq
        exact ⟨0, by simp, Nat.zero_lt_succ _, rfl⟩
      · simp only [heq, ↓reduceIte]
        have hmem : c ∈ ds := by
          rcases List.mem_cons.mp h with rfl | hds
          · exact absurd rfl heq
          · exact hds
        obtain ⟨idx, hidx, hlt, hget⟩ := findClauseIdx_of_mem hmem
        refine ⟨idx + 1, ?_, Nat.succ_lt_succ hlt, hget⟩
        simp [hidx]

private def ls0SplitEmbedStep {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁))
    (curLen : Nat) (idxMap : List Nat) :
    LS0SplitDAGStep (n₀ + n₁) → List (LS0SplitDAGStep (n₁ + n₀ + cnf.length)) × Nat
  | .axiomClause c =>
      match findClauseIdx? c cnf with
      | some idx =>
          if hlt : idx < cnf.length then
            let c' := cnf[idx]'hlt
            let s1 : LS0SplitDAGStep (n₁ + n₀ + cnf.length) :=
              .axiomClause (bridgeAClause ⟨idx, hlt⟩ c')
            let s2 : LS0SplitDAGStep (n₁ + n₀ + cnf.length) :=
              .axiomClause (bridgeBClause ⟨idx, hlt⟩ c')
            ([s1, s2, .add curLen (curLen + 1)], curLen + 2)
          else ([.axiomOne], curLen)
      | none => ([.axiomOne], curLen)
  | .axiomNonneg v => ([.axiomNonneg (embedSplitVar v)], curLen)
  | .axiomUpper v => ([.axiomUpper (embedSplitVar v)], curLen)
  | .axiomOne => ([.axiomOne], curLen)
  | .add i j => ([.add (idxMap.getD i 0) (idxMap.getD j 0)], curLen)
  | .scale c i => ([.scale c (idxMap.getD i 0)], curLen)
  | .cgDiv d i => ([.cgDiv d (idxMap.getD i 0)], curLen)
  | .branchVar v i₀ i₁ α β target =>
      ([.branchVar (embedSplitVar v) (idxMap.getD i₀ 0) (idxMap.getD i₁ 0) α β
        (embedQLineq target)], curLen)
  | .splitCut π π₀ i₀ i₁ α β target =>
      ([.splitCut (embedSplitIntVec π) π₀ (idxMap.getD i₀ 0) (idxMap.getD i₁ 0) α β
        (embedQLineq target)], curLen)

private def ls0SplitEmbedSteps {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁)) :
    List (LS0SplitDAGStep (n₀ + n₁)) → List Nat → Nat →
      List (LS0SplitDAGStep (n₁ + n₀ + cnf.length)) × Nat
  | [], _, lastIdx => ([], lastIdx)
  | s :: ss, idxMap, curLen =>
      let (out, outIdx) := ls0SplitEmbedStep cnf curLen idxMap s
      let (rest, lastIdx) := ls0SplitEmbedSteps cnf ss (idxMap ++ [outIdx]) (curLen + out.length)
      (out ++ rest, lastIdx)

private theorem bridgeSplitCNF_maxZLiteralsB_le_one {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁)) :
    maxZLiterals (bridgeSplitCNF cnf).clausesB ≤ 1 := by
  dsimp only [bridgeSplitCNF, maxZLiterals]
  suffices h : ∀ (idxs : List (Fin cnf.length)) (init : Nat), init ≤ 1 →
      (idxs.map fun i => bridgeBClause i (cnf[i.val]'i.isLt)).foldl
        (fun m c => max m (zVarsOfClause (nA := n₁) (nB := n₀) (nZ := cnf.length) c).length) init ≤ 1 from
    h (List.finRange cnf.length) 0 (by omega)
  intro idxs
  induction idxs with
  | nil => intro init hi; exact hi
  | cons i is ih =>
      intro init hi
      simp only [List.map_cons, List.foldl_cons]
      apply ih
      refine max_le hi ?_
      dsimp only [bridgeBClause]
      have hz0 : ∀ cs : Clause n₀,
          (zVarsOfClause (nA := n₁) (nB := n₀) (nZ := cnf.length)
            (cs.map (fun l => ⟨splitVarY n₁ n₀ cnf.length l.var, l.sign⟩) ++
              [⟨splitVarZ n₁ n₀ cnf.length i, false⟩])).length ≤ 1 := by
        intro cs
        induction cs with
        | nil =>
            simp only [List.map_nil, List.nil_append, zVarsOfClause]
            dsimp only [splitVarZ]
            have hge : n₁ + n₀ ≤ n₁ + n₀ + i.val := by omega
            simp only [hge, ↓reduceDIte, List.length_cons, List.length_nil]
            exact le_refl _
        | cons l ls ihs =>
            simp only [List.map_cons, List.cons_append, zVarsOfClause]
            have hlt : ¬ (n₁ + n₀ ≤ (splitVarY n₁ n₀ cnf.length l.var).val) := by
              dsimp only [splitVarY]; omega
            simp only [hlt, ↓reduceDIte]
            exact ihs
      exact hz0 _

private theorem ls0SplitEmbedSteps_inv {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁)) :
    ∀ (ss : List (LS0SplitDAGStep (n₀ + n₁))) (prev : List (QLineq (n₀ + n₁)))
      (prev' : List (QLineq (n₁ + n₀ + cnf.length))) (idxMap : List Nat) (lastIdx : Nat),
      ls0SplitStepsValid cnf prev ss = true →
      (∀ s ∈ ss, IsNonSplitLocalStep n₀ n₁ s) →
      idxMap.length = prev.length →
      (ss = [] → prev ≠ [] → lastIdx = prev'.length - 1 ∧
        prev'.getD lastIdx (.zero (n₁ + n₀ + cnf.length)) =
          embedQLineq (prev.getD (prev.length - 1) (.zero (n₀ + n₁)))) →
      (∀ i < prev.length, idxMap.getD i 0 < prev'.length ∧
        prev'.getD (idxMap.getD i 0) (.zero (n₁ + n₀ + cnf.length)) =
          embedQLineq (prev.getD i (.zero (n₀ + n₁)))) →
      let res := ls0SplitEmbedSteps cnf ss idxMap prev'.length
      res.1.length ≤ 3 * ss.length ∧
      ls0SplitStepsValid (bridgeSplitCNF cnf).toCNF prev' res.1 = true ∧
      (∀ s' ∈ res.1, IsSplitLocalStep n₁ n₀ cnf.length s') ∧
      (ss ≠ [] →
        let f' := ls0SplitRun prev' res.1
        0 < res.1.length ∧
        f'.getD (prev'.length + res.1.length - 1) (.zero (n₁ + n₀ + cnf.length)) =
          embedQLineq ((ls0SplitRun prev ss).getD (prev.length + ss.length - 1) (.zero (n₀ + n₁)))) := by
  intro ss
  induction ss with
  | nil =>
      intro prev prev' idxMap _ _ _ _ _ _
      exact ⟨Nat.zero_le _, rfl, fun _ h => False.elim (List.not_mem_nil h), fun hne => absurd rfl hne⟩
  | cons s ss ih =>
      intro prev prev' idxMap _ hval hloc hmlen _ hinv
      dsimp only [ls0SplitStepsValid] at hval; rw [Bool.and_eq_true] at hval
      have hs_loc := hloc s List.mem_cons_self
      let stepOut := ls0SplitEmbedStep cnf prev'.length idxMap s
      have hstep : 1 ≤ stepOut.1.length ∧ stepOut.1.length ≤ 3 ∧
          stepOut.2 = prev'.length + stepOut.1.length - 1 ∧
          ls0SplitStepsValid (bridgeSplitCNF cnf).toCNF prev' stepOut.1 = true ∧
          (∀ s' ∈ stepOut.1, IsSplitLocalStep n₁ n₀ cnf.length s') ∧
          (ls0SplitRun prev' stepOut.1).getD stepOut.2 (.zero (n₁ + n₀ + cnf.length)) =
            embedQLineq (s.ineq prev) := by
        cases s with
        | axiomClause c =>
            dsimp only [LS0SplitDAGStep.isValid] at hval
            have hc := decide_eq_true_eq.mp hval.1
            obtain ⟨idx, hidx, hlt, heqc⟩ := findClauseIdx_of_mem hc
            dsimp only [stepOut, ls0SplitEmbedStep]
            rw [hidx]; simp only [hlt, ↓reduceDIte]
            have hA : bridgeAClause ⟨idx, hlt⟩ (cnf[idx]'hlt) ∈ (bridgeSplitCNF cnf).toCNF := by
              rw [SplitCNF.toCNF, List.mem_append]; left
              exact List.mem_map.mpr ⟨⟨idx, hlt⟩, List.mem_finRange _, rfl⟩
            have hB : bridgeBClause ⟨idx, hlt⟩ (cnf[idx]'hlt) ∈ (bridgeSplitCNF cnf).toCNF := by
              rw [SplitCNF.toCNF, List.mem_append]; right
              exact List.mem_map.mpr ⟨⟨idx, hlt⟩, List.mem_finRange _, rfl⟩
            let c' := cnf[idx]'hlt
            let qa := QLineq.ofClause (bridgeAClause ⟨idx, hlt⟩ c')
            let qb := QLineq.ofClause (bridgeBClause ⟨idx, hlt⟩ c')
            have hv1 : (LS0SplitDAGStep.axiomClause (bridgeAClause ⟨idx, hlt⟩ c')).isValid
                (bridgeSplitCNF cnf).toCNF prev' = true := decide_eq_true_eq.mpr hA
            have hv2 : (LS0SplitDAGStep.axiomClause (bridgeBClause ⟨idx, hlt⟩ c')).isValid
                (bridgeSplitCNF cnf).toCNF (prev' ++ [qa]) = true :=
              decide_eq_true_eq.mpr hB
            have hv3 : (LS0SplitDAGStep.add prev'.length (prev'.length + 1)).isValid
                (bridgeSplitCNF cnf).toCNF ((prev' ++ [qa]) ++ [qb]) = true := by
              dsimp only [LS0SplitDAGStep.isValid]
              simp only [List.length_append, List.length_singleton, Bool.and_eq_true,
                decide_eq_true_eq]
              omega
            refine ⟨by simp, by simp, by simp, ?_, ?_, ?_⟩
            · dsimp only [ls0SplitStepsValid, ls0SplitRun, LS0SplitDAGStep.ineq]
              rw [hv1, hv2, hv3]; rfl
            · intro s' hs'
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
              rcases hs' with rfl | rfl | rfl <;> trivial
            · dsimp only [ls0SplitRun, LS0SplitDAGStep.ineq]
              have hg1 : ((prev' ++ [qa]) ++ [qb]).getD prev'.length
                  (.zero (n₁ + n₀ + cnf.length)) = qa := by
                simp only [List.append_assoc, List.cons_append, List.nil_append,
                  List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
                  Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
              have hg2 : ((prev' ++ [qa]) ++ [qb]).getD (prev'.length + 1)
                  (.zero (n₁ + n₀ + cnf.length)) = qb := by
                simp only [List.append_assoc, List.cons_append, List.nil_append,
                  List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ 1)]
                have hz1 : prev'.length + 1 - prev'.length = 1 := by omega
                rw [hz1]; rfl
              rw [hg1, hg2]
              have hget_last : (((prev' ++ [qa]) ++ [qb]) ++ [qa.add qb]).getD (prev'.length + 2)
                  (.zero (n₁ + n₀ + cnf.length)) = qa.add qb := by
                simp only [List.append_assoc, List.cons_append, List.nil_append,
                  List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ 2)]
                have hz2 : prev'.length + 2 - prev'.length = 2 := by omega
                rw [hz2]; rfl
              rw [hget_last]; dsimp only [qa, qb, c']; rw [qLineq_bridge_sum, heqc]
        | axiomNonneg v =>
            refine ⟨by simp [stepOut, ls0SplitEmbedStep], by simp [stepOut, ls0SplitEmbedStep],
              by simp [stepOut, ls0SplitEmbedStep], by rfl,
              fun s' hs' => by simp [stepOut, ls0SplitEmbedStep] at hs'; subst hs'; trivial, ?_⟩
            simp [stepOut, ls0SplitEmbedStep, ls0SplitRun, LS0SplitDAGStep.ineq,
              List.getD, embedQLineq_varNonneg]
        | axiomUpper v =>
            refine ⟨by simp [stepOut, ls0SplitEmbedStep], by simp [stepOut, ls0SplitEmbedStep],
              by simp [stepOut, ls0SplitEmbedStep], by rfl,
              fun s' hs' => by simp [stepOut, ls0SplitEmbedStep] at hs'; subst hs'; trivial, ?_⟩
            simp [stepOut, ls0SplitEmbedStep, ls0SplitRun, LS0SplitDAGStep.ineq,
              List.getD, embedQLineq_varUpper]
        | axiomOne =>
            refine ⟨by simp [stepOut, ls0SplitEmbedStep], by simp [stepOut, ls0SplitEmbedStep],
              by simp [stepOut, ls0SplitEmbedStep], by rfl,
              fun s' hs' => by simp [stepOut, ls0SplitEmbedStep] at hs'; subst hs'; trivial, ?_⟩
            simp [stepOut, ls0SplitEmbedStep, ls0SplitRun, LS0SplitDAGStep.ineq,
              List.getD, embedQLineq_one]
        | add i j =>
            dsimp only [LS0SplitDAGStep.isValid] at hval
            rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hval
            rcases hinv i hval.1.1 with ⟨hi', hgi⟩; rcases hinv j hval.1.2 with ⟨hj', hgj⟩
            refine ⟨by simp [stepOut, ls0SplitEmbedStep], by simp [stepOut, ls0SplitEmbedStep],
              by simp [stepOut, ls0SplitEmbedStep], ?_,
              fun s' hs' => by simp [stepOut, ls0SplitEmbedStep] at hs'; subst hs'; trivial, ?_⟩
            · dsimp only [stepOut, ls0SplitEmbedStep, ls0SplitStepsValid, LS0SplitDAGStep.isValid]
              rw [Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
              exact ⟨hi', hj'⟩
            · simp only [stepOut, ls0SplitEmbedStep, ls0SplitRun, LS0SplitDAGStep.ineq,
                getD_append_right_eq]
              rw [hgi, hgj, ← embedQLineq_add]
        | scale c i =>
            dsimp only [LS0SplitDAGStep.isValid] at hval
            rw [Bool.and_eq_true, decide_eq_true_eq] at hval
            rcases hinv i hval.1.1 with ⟨hi', hgi⟩
            refine ⟨by simp [stepOut, ls0SplitEmbedStep], by simp [stepOut, ls0SplitEmbedStep],
              by simp [stepOut, ls0SplitEmbedStep], ?_,
              fun s' hs' => by simp [stepOut, ls0SplitEmbedStep] at hs'; subst hs'; trivial, ?_⟩
            · dsimp only [stepOut, ls0SplitEmbedStep, ls0SplitStepsValid, LS0SplitDAGStep.isValid]
              rw [Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨hi', hval.1.2⟩
            · simp only [stepOut, ls0SplitEmbedStep, ls0SplitRun, LS0SplitDAGStep.ineq,
                getD_append_right_eq]
              rw [hgi, ← embedQLineq_scale]
        | cgDiv d i =>
            dsimp only [LS0SplitDAGStep.isValid] at hval
            rw [Bool.and_eq_true] at hval
            have hi := decide_eq_true_eq.mp hval.1.1
            rcases hinv i hi with ⟨hi', hgi⟩
            refine ⟨by simp [stepOut, ls0SplitEmbedStep], by simp [stepOut, ls0SplitEmbedStep],
              by simp [stepOut, ls0SplitEmbedStep], ?_,
              fun s' hs' => by simp [stepOut, ls0SplitEmbedStep] at hs'; subst hs'; trivial, ?_⟩
            · dsimp only [stepOut, ls0SplitEmbedStep, ls0SplitStepsValid, LS0SplitDAGStep.isValid]
              rw [Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
              refine ⟨hi', ?_⟩
              rw [hgi]; exact embedQLineq_isIntMultiple hval.1.2
            · simp only [stepOut, ls0SplitEmbedStep, ls0SplitRun, LS0SplitDAGStep.ineq,
                getD_append_right_eq]
              rw [hgi, ← embedQLineq_cgDiv]
        | branchVar v i₀ i₁ α β target =>
            dsimp only [LS0SplitDAGStep.isValid] at hval
            simp only [Bool.and_eq_true, decide_eq_true_eq, QLineq.beq_iff] at hval
            rcases hval.1 with ⟨⟨⟨⟨⟨hi0, hi1⟩, hα⟩, hβ⟩, h0⟩, h1⟩
            rcases hinv i₀ hi0 with ⟨hi0', hg0⟩; rcases hinv i₁ hi1 with ⟨hi1', hg1⟩
            refine ⟨by simp [stepOut, ls0SplitEmbedStep], by simp [stepOut, ls0SplitEmbedStep],
              by simp [stepOut, ls0SplitEmbedStep], ?_, fun s' hs' => ?_, ?_⟩
            · dsimp only [stepOut, ls0SplitEmbedStep, ls0SplitStepsValid, LS0SplitDAGStep.isValid]
              simp only [Bool.and_eq_true, decide_eq_true_eq, QLineq.beq_iff, Bool.and_true]
              refine ⟨⟨⟨⟨⟨hi0', hi1'⟩, hα⟩, hβ⟩, ?_⟩, ?_⟩
              · rw [hg0, h0, embedQLineq_addVarTerm]
              · rw [hg1, h1, embedQLineq_addVarTerm]
            · simp only [stepOut, ls0SplitEmbedStep, List.mem_singleton] at hs'; subst hs'
              trivial
            · simp only [stepOut, ls0SplitEmbedStep, ls0SplitRun, LS0SplitDAGStep.ineq,
                List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
                Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        | splitCut π π₀ i₀ i₁ α β target =>
            dsimp only [LS0SplitDAGStep.isValid] at hval
            simp only [Bool.and_eq_true, decide_eq_true_eq, QLineq.beq_iff] at hval
            rcases hval.1 with ⟨⟨⟨⟨⟨hi0, hi1⟩, hα⟩, hβ⟩, h0⟩, h1⟩
            rcases hinv i₀ hi0 with ⟨hi0', hg0⟩; rcases hinv i₁ hi1 with ⟨hi1', hg1⟩
            refine ⟨by simp [stepOut, ls0SplitEmbedStep], by simp [stepOut, ls0SplitEmbedStep],
              by simp [stepOut, ls0SplitEmbedStep], ?_, fun s' hs' => ?_, ?_⟩
            · dsimp only [stepOut, ls0SplitEmbedStep, ls0SplitStepsValid, LS0SplitDAGStep.isValid]
              simp only [Bool.and_eq_true, decide_eq_true_eq, QLineq.beq_iff, Bool.and_true]
              refine ⟨⟨⟨⟨⟨hi0', hi1'⟩, hα⟩, hβ⟩, ?_⟩, ?_⟩
              · rw [hg0, h0, embedQLineq_addIntLin]
              · rw [hg1, h1, embedQLineq_addIntLin]
            · simp only [stepOut, ls0SplitEmbedStep, List.mem_singleton] at hs'; subst hs'
              dsimp only [IsSplitLocalStep, IntVecLocalX, IntVecLocalY, embedSplitIntVec]
              rcases hs_loc with hzero1 | hzero0
              · right; intro w hw
                split_ifs with h1 h2
                · exact hzero1 (rightVar ⟨w.val, h1⟩) (by dsimp only [rightVar]; omega)
                · omega
                · rfl
              · left; intro w hw
                split_ifs with h1 h2
                · omega
                · exact hzero0 (leftVar ⟨w.val - n₁, by omega⟩) (by dsimp only [leftVar]; omega)
                · rfl
            · simp only [stepOut, ls0SplitEmbedStep, ls0SplitRun, LS0SplitDAGStep.ineq,
                List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
                Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      let prev1 := prev ++ [s.ineq prev]
      let prev1' := ls0SplitRun prev' stepOut.1
      have hlen1' : prev1'.length = prev'.length + stepOut.1.length :=
        ls0SplitRun_length_local prev' stepOut.1
      have hmlen1 : (idxMap ++ [stepOut.2]).length = prev1.length := by simp [prev1, hmlen]
      have hinv1 : ∀ i < prev1.length, (idxMap ++ [stepOut.2]).getD i 0 < prev1'.length ∧
          prev1'.getD ((idxMap ++ [stepOut.2]).getD i 0) (.zero (n₁ + n₀ + cnf.length)) =
            embedQLineq (prev1.getD i (.zero (n₀ + n₁))) := by
        intro i hi
        by_cases hlt : i < prev.length
        · have hg := getD_append_left (l₁ := idxMap) (l₂ := [stepOut.2]) (i := i) (by omega) 0
          have hgp := getD_append_left (l₁ := prev) (l₂ := [s.ineq prev]) hlt (.zero (n₀ + n₁))
          rcases hinv i hlt with ⟨hii, hgi⟩
          have hpref := ls0SplitRun_prefix_getD_local stepOut.1 prev' hii
          rw [hg, hgp]
          refine ⟨by omega, ?_⟩
          dsimp only [prev1']; rw [hpref, hgi]
        · have heq : i = prev.length := by dsimp only [prev1] at hi; simp at hi; omega
          subst heq
          have hg : (idxMap ++ [stepOut.2]).getD prev.length 0 = stepOut.2 := by
            rw [← hmlen]; exact getD_append_right_eq idxMap stepOut.2 0
          have hgp : prev1.getD prev.length (.zero (n₀ + n₁)) = s.ineq prev :=
            getD_append_right_eq prev _ _
          rw [hg, hgp]
          refine ⟨?_, hstep.2.2.2.2.2⟩
          rw [hlen1', hstep.2.2.1]; have := hstep.1; omega
      have hlast0 : ss = [] → prev1 ≠ [] →
          stepOut.2 = prev1'.length - 1 ∧
            prev1'.getD stepOut.2 (.zero (n₁ + n₀ + cnf.length)) =
              embedQLineq (prev1.getD (prev1.length - 1) (.zero (n₀ + n₁))) := by
        intro _ _
        refine ⟨by rw [hlen1', hstep.2.2.1], ?_⟩
        rw [hstep.2.2.2.2.2]
        have hgp : prev1.getD (prev1.length - 1) (.zero (n₀ + n₁)) = s.ineq prev := by
          dsimp only [prev1]; rw [List.length_append, List.length_singleton, Nat.add_sub_cancel]
          exact getD_append_right_eq prev _ _
        rw [hgp]
      have ih_rec := ih prev1 prev1' (idxMap ++ [stepOut.2]) stepOut.2 hval.2
        (fun t ht => hloc t (List.mem_cons_of_mem _ ht)) hmlen1 hlast0 hinv1
      rw [hlen1'] at ih_rec
      dsimp only [ls0SplitEmbedSteps]
      dsimp only [stepOut] at hstep ih_rec hlen1'
      change _ ≤ _ ∧ _ ∧ _ ∧ _
      refine ⟨?_, ?_, ?_, fun _ => ?_⟩
      · rw [List.length_append]; have := ih_rec.1; have := hstep.2.1; simp only [List.length_cons] at *; omega
      · rw [ls0SplitStepsValid_append_local, Bool.and_eq_true]
        refine ⟨hstep.2.2.2.1, ?_⟩
        dsimp only [prev1'] at ih_rec
        exact ih_rec.2.1
      · intro s' hs'
        rw [List.mem_append] at hs'
        rcases hs' with h1 | h2
        · exact hstep.2.2.2.2.1 s' h1
        · exact ih_rec.2.2.1 s' h2
      · rw [ls0SplitRun_append_local]
        refine ⟨by rw [List.length_append]; have := hstep.1; omega, ?_⟩
        cases ss with
        | nil =>
            dsimp only [ls0SplitEmbedSteps, ls0SplitRun]
            rw [List.append_nil]
            have heq1 : prev'.length + (ls0SplitEmbedStep cnf prev'.length idxMap s).1.length - 1 =
                (ls0SplitEmbedStep cnf prev'.length idxMap s).2 := hstep.2.2.1.symm
            have heq2 : prev.length + [s].length - 1 = prev.length := by simp
            rw [heq1, heq2, hstep.2.2.2.2.2, getD_append_right_eq]
        | cons t ts =>
            have hrec := ih_rec.2.2.2 (List.cons_ne_nil t ts)
            have heq1 : prev'.length + ((ls0SplitEmbedStep cnf prev'.length idxMap s).1 ++
                (ls0SplitEmbedSteps cnf (t :: ts)
                  (idxMap ++ [(ls0SplitEmbedStep cnf prev'.length idxMap s).2])
                  (prev'.length + (ls0SplitEmbedStep cnf prev'.length idxMap s).1.length)).1).length - 1 =
                (prev'.length + (ls0SplitEmbedStep cnf prev'.length idxMap s).1.length) +
                  (ls0SplitEmbedSteps cnf (t :: ts)
                    (idxMap ++ [(ls0SplitEmbedStep cnf prev'.length idxMap s).2])
                    (prev'.length + (ls0SplitEmbedStep cnf prev'.length idxMap s).1.length)).1.length - 1 := by
              rw [List.length_append]; omega
            have heq2 : prev.length + (s :: t :: ts).length - 1 =
                prev1.length + (t :: ts).length - 1 := by
              dsimp only [prev1]; rw [List.length_append, List.length_singleton]; simp; omega
            dsimp only [ls0SplitRun] at hrec ⊢
            dsimp only [prev1'] at hrec
            dsimp only [stepOut] at hrec
            rw [heq1, heq2]
            exact hrec.2

/-- **Partitioned `X₀, X₁`-Unsatisfiability Certificates from Split-Local / Pure `LS₀` DAG
Proofs (`[propext, Quot.sound]`):**
Every `LS0SplitDAGProof cnf` over `n₀ + n₁` variables whose general split cuts are block-local
to `X₀` or `X₁` (`IsNonSplitLocalProof`) constructively yields a fan-in-`2` `AllBinaryMRC`
`WellFormed` `IsRealUnsatCertificate cnf C` of size `≤ 6 * π.size + 1`. -/
theorem ls0SplitDAG_to_monotone_real_unsatCert {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁))
    (π : LS0SplitDAGProof cnf) (hloc : IsNonSplitLocalProof (n₀ := n₀) (n₁ := n₁) π) :
    ∃ C : MonotoneRealCircuit cnf.length,
      C.WellFormed ∧
      AllBinaryMRC C ∧
      C.size ≤ 6 * π.size + 1 ∧
      IsRealUnsatCertificate cnf C := by
  have hinv := ls0SplitEmbedSteps_inv cnf π.steps [] [] [] 0 π.valid hloc rfl
    (fun hnil => absurd hnil π.nonempty) (fun _ h => absurd h (Nat.not_lt_zero _))
  let S := bridgeSplitCNF cnf
  let steps' := (ls0SplitEmbedSteps cnf π.steps [] 0).1
  have hrec := hinv.2.2.2 π.nonempty
  let ρ : LS0SplitDAGProof S.toCNF :=
    { steps := steps'
      valid := hinv.2.1
      nonempty := List.ne_nil_of_length_pos hrec.1
      last_contra := by
        have heq := hrec.2
        simp only [List.length_nil, Nat.zero_add] at heq
        rw [heq]
        exact embedQLineq_isContradiction _ π.last_contra }
  have hinterp := ls0SplitDAG_to_monotone_real_interpolant S (Or.inl (bridgeSplitCNF_zPosOnlyInA cnf))
    ρ hinv.2.2.1
  obtain ⟨C, hwf, hbin, hsz, hsep⟩ := hinterp
  refine ⟨C, hwf, hbin, ?_, ?_⟩
  · have hmaxA : maxZLiterals S.clausesA ≤ 1 := bridgeSplitCNF_maxZLiterals_le_one cnf
    have hmaxB : maxZLiterals S.clausesB ≤ 1 := bridgeSplitCNF_maxZLiteralsB_le_one cnf
    have hm : max 2 (max (maxZLiterals S.clausesA) (maxZLiterals S.clausesB)) = 2 := by omega
    rw [hm] at hsz
    have hρ : ρ.size ≤ 3 * π.size := hinv.1
    omega
  · dsimp only [IsRealUnsatCertificate]
    rw [isRealGammaCertificate_iff_vecs]
    refine ⟨hwf, fun α₁ _ => hsep.1 (certVec1 cnf α₁) ⟨α₁, bridgeSplitCNF_evalA_certVec1 cnf α₁⟩,
      fun α₀ _ => hsep.2 (certVec0 cnf α₀) ⟨α₀, bridgeSplitCNF_evalB_certVec0 cnf α₀⟩⟩

/-- **Partitioned Unsatisfiability Certificates from Pure `LS₀` (`N₀`) DAG Proofs:**
Every unrestricted `PureLS0DAGProof cnf` over `n₀ + n₁` variables directly yields an
`AllBinaryMRC`, `WellFormed` `IsRealUnsatCertificate cnf C` of size `≤ 6 * π.size + 1`. -/
theorem pureLS0DAG_to_monotone_real_unsatCert {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁))
    (π : PureLS0DAGProof cnf) :
    ∃ C : MonotoneRealCircuit cnf.length,
      C.WellFormed ∧
      AllBinaryMRC C ∧
      C.size ≤ 6 * π.size + 1 ∧
      IsRealUnsatCertificate cnf C :=
  ls0SplitDAG_to_monotone_real_unsatCert cnf π.toLS0SplitDAGProof (pureLS0DAG_isNonSplitLocal π)

