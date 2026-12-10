/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.SymmDiff
import Mathlib.LinearAlgebra.Matrix.Rank
import PNP.Nisan91NonCommABPCore
import PNP.RestrictedParseTreeNCCircuitPITCore
import PNP.FLOS20NonAssocHankelRankCore

/-!
# FLOS '20 Parse-Tree & Global Block-Aligned Hankel Decomposition (Lemma 9, Thms 12–16, Lemmas 28–29)

This module formalizes the core Hankel-matrix decomposition theorems of:

- Nathanaël Fijalkow, Guillaume Lagarde, Pierre Ohlmann, and Olivier Serre,
  *Lower Bounds for Arithmetic Circuits via the Hankel Matrix*,
  *37th International Symposium on Theoretical Aspects of Computer Science (STACS 2020)*,
  LIPIcs Vol. 154, pp. 24:1–24:16, `https://doi.org/10.4230/LIPIcs.STACS.2020.24`
  (journal version: *Computational Complexity* 30(1), 2021,
  `https://doi.org/10.1007/s00037-021-00214-1`; full technical appendices: HAL `hal-02440692`).

## Main Results

1. **Live `ParseNCCircuit` & `intervalSplitMat` Bridges (`Section 1`):**
   - Exact rank equality `partDerivMat_ofNCPoly_interval_rank` bridging `partDerivMat` to
     `PNP.RestrictedParseTreeNCCircuitPITCore.intervalSplitMat`.
   - Exact size-preserving compiler `compileParseNCCircuit` from `ParseNCCircuit F n` to
     `NonAssocCircuit F (Fin n)` matching every per-shape component `evalShapeGate` and `parseSet`.
2. **Symmetric-Difference Set Distance & Lemma 9 (`Section 2`):**
   - Defines `setDist A B := min (symmDiff A B).card (symmDiff Aᶜ B).card`, proves complement
     invariance `partDerivMat_compl_rank`, single-element flip rank bounds, and FLOS '20 Lemma 9:
     `(partDerivMat f A).rank ≤ |X| ^ setDist A B * (partDerivMat f B).rank`.
3. **Non-Commutative Parse-Tree & Global Interval Decompositions (`Section 3`, Thms 12 & 13, Lemma 28):**
   - Proves Theorem 12: `(partDerivMat (assocProj d C.evalOut) A).rank ≤ |PT(C)| * |X|^δ * C.size`.
   - Proves Lemma 28 (independent `C_I × T_I` factorization `partDerivMat f_I I = L * H_f * R`)
     and Theorem 13: `(partDerivMat (assocProj d C.evalOut) A).rank ≤ d^2 * |X|^δ * C.size`,
     together with direct corollaries for `ParseNCCircuit F n`.
4. **Commutative Set-Multilinear Parse-Tree & Global Subset Decompositions (`Section 4`, Thms 15 & 16,
   Lemma 29):**
   - Defines commutative set-multilinear parse trees `CommSMShape d` (`T_d`), proves Theorem 15
     (`≤ |PT(C)| * n^δ * C.size`), Lemma 29 (factoring `partDerivMat f_B B` inside the single
     Hankel block `commHankelBlock B C.evalCommOut`), and Theorem 16 (`≤ 2^d * n^δ * C.size`)
     for arbitrary `NonAssocCircuit F (Fin d × Fin n)` over every `[Field F]`.
-/

set_option autoImplicit false

namespace PNP.FLOS20ParseTreeHankelDecompCore

open scoped BigOperators
open Matrix
open PNP.Nisan91NonCommABPCore
open PNP.RestrictedParseTreeNCCircuitPITCore
open PNP.FLOS20NonAssocHankelRankCore

/-! ## Section 1: Live `ParseNCCircuit` Compiler & `intervalSplitMat` Rank Bridge -/

/-- View a non-commutative polynomial `f : NCPoly F n` at degree `d` as a function
`(Fin d → Fin n) → F`. -/
def ofNCPoly {F : Type*} [Semiring F] {n : Nat} (d : Nat) (f : NCPoly F n) :
    (Fin d → Fin n) → F :=
  fun w => ncCoeff (List.ofFn w) f

/-- Contiguous interval subset `{ i : Fin d | a ≤ i < a + m }`. -/
def intervalFinset (d a m : Nat) : Finset (Fin d) :=
  Finset.univ.filter fun i : Fin d => a ≤ i.val ∧ i.val < a + m

/-- Exact rank bridge between `partDerivMat (ofNCPoly d f) (intervalFinset d a m)` and
`intervalSplitMat f d a m`. -/
theorem partDerivMat_ofNCPoly_interval_rank {F : Type*} [Field F] {n d a m : Nat}
    (ham : a + m ≤ d) (f : NCPoly F n) :
    (partDerivMat (ofNCPoly d f) (intervalFinset d a m)).rank = (intervalSplitMat f d a m).rank := by
  let I := intervalFinset d a m
  let eL : { i : Fin d // i ∉ I } ≃ Fin a ⊕ Fin (d - (a + m)) :=
    { toFun := fun i =>
        if h1 : i.1.val < a then Sum.inl ⟨i.1.val, h1⟩
        else Sum.inr ⟨i.1.val - (a + m), by
          have hi2 := i.2; simp only [I, intervalFinset, Finset.mem_filter, Finset.mem_univ,
            true_and, not_and, not_lt] at hi2
          have := hi2 (Nat.le_of_not_lt h1); omega⟩
      invFun := fun s => match s with
        | Sum.inl j => ⟨⟨j.val, by omega⟩, by
            simp only [I, intervalFinset, Finset.mem_filter, Finset.mem_univ, true_and, not_and]; omega⟩
        | Sum.inr j => ⟨⟨a + m + j.val, by omega⟩, by
            simp only [I, intervalFinset, Finset.mem_filter, Finset.mem_univ, true_and, not_and]; omega⟩
      left_inv := fun ⟨i, hi⟩ => by
        dsimp only; split_ifs with h1
        · rfl
        · apply Subtype.ext; apply Fin.ext
          simp only [I, intervalFinset, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hi
          have := hi (Nat.le_of_not_lt h1); dsimp only; omega
      right_inv := fun s => by cases s with
        | inl j => simp [j.isLt]
        | inr j => simp [show ¬ (a + m + j.val < a) by omega] }
  let eM : { i : Fin d // i ∈ I } ≃ Fin m :=
    { toFun := fun i => ⟨i.1.val - a, by
        have hi := i.2; simp only [I, intervalFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega⟩
      invFun := fun j => ⟨⟨a + j.val, by omega⟩, by
        simp only [I, intervalFinset, Finset.mem_filter, Finset.mem_univ, true_and]; omega⟩
      left_inv := fun ⟨i, hi⟩ => by
        apply Subtype.ext; apply Fin.ext
        simp only [I, intervalFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hi; dsimp only; omega
      right_inv := fun _ => Fin.ext (by simp) }
  let eRows : ((Fin a → Fin n) × (Fin (d - (a + m)) → Fin n)) ≃ ({ i : Fin d // i ∉ I } → Fin n) :=
    { toFun := fun p i => match eL i with | Sum.inl j => p.1 j | Sum.inr j => p.2 j
      invFun := fun u => (fun j => u (eL.symm (Sum.inl j)), fun j => u (eL.symm (Sum.inr j)))
      left_inv := fun _ => Prod.ext (funext fun _ => by simp) (funext fun _ => by simp)
      right_inv := fun u => funext fun i => by
        dsimp only; cases h : eL i with
        | inl j => exact congrArg u (by rw [← h, Equiv.symm_apply_apply])
        | inr j => exact congrArg u (by rw [← h, Equiv.symm_apply_apply]) }
  let eCols : (Fin m → Fin n) ≃ ({ i : Fin d // i ∈ I } → Fin n) :=
    Equiv.arrowCongr eM.symm (Equiv.refl (Fin n))
  have hsub : intervalSplitMat f d a m = (partDerivMat (ofNCPoly d f) I).submatrix eRows eCols := by
    ext p wM; simp only [intervalSplitMat, Matrix.submatrix_apply, partDerivMat, Matrix.of_apply, ofNCPoly]
    congr 1; apply List.ext_getElem
    · simp only [List.length_append, List.length_ofFn]; omega
    · intro i hi1 hi2
      rw [List.length_ofFn] at hi2
      simp only [List.getElem_append, List.length_append, List.length_ofFn, List.getElem_ofFn, interleave]
      by_cases hi : (⟨i, hi2⟩ : Fin d) ∈ I
      · have hi' : a ≤ i ∧ i < a + m := by simpa [I, intervalFinset] using hi
        have h1 : ¬ (i < a) := by omega
        simp [hi, hi'.2, h1, eCols, eM]
      · simp only [hi, ↓reduceDIte, eRows, eL]
        by_cases h1 : i < a
        · have h2 : i < a + m := by omega
          simp [h1, h2]
        · have h2 : ¬ (i < a + m) := by
            simp only [I, intervalFinset, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hi
            have := hi (Nat.le_of_not_lt h1); omega
          simp [h1, h2]
  rw [hsub, matrix_rank_submatrix_equiv]

/-- Word coefficient of a product of homogeneous non-commutative polynomials factors on matching
prefix/suffix lengths. -/
theorem ncCoeff_mul_of_isHomog {F : Type*} [Semiring F] {n d₁ d₂ : Nat}
    {f₁ f₂ : NCPoly F n} (h₁ : IsHomogNCPoly d₁ f₁) (_h₂ : IsHomogNCPoly d₂ f₂)
    {w₁ w₂ : List (Fin n)} (hw₁ : w₁.length = d₁) (hw₂ : w₂.length = d₂) :
    ncCoeff (w₁ ++ w₂) (f₁ * f₂) = ncCoeff w₁ f₁ * ncCoeff w₂ f₂ := by
  rw [ncCoeff_mul]
  have hlt : d₁ < (w₁ ++ w₂).length + 1 := by rw [List.length_append, hw₁, hw₂]; omega
  rw [Finset.sum_eq_single ⟨d₁, hlt⟩]
  · dsimp only; rw [← hw₁, List.take_left, List.drop_left]
  · intro k _ hk
    by_cases h0 : ncCoeff ((w₁ ++ w₂).take k.val) f₁ = 0
    · rw [h0, zero_mul]
    · exfalso; have hlen := h₁ _ h0
      rw [List.length_take] at hlen
      have hlen2 : (w₁ ++ w₂).length = d₁ + d₂ := by rw [List.length_append, hw₁, hw₂]
      have hkeq : k.val = d₁ := by omega
      exact hk (Fin.ext hkeq)
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Recursive linear-combination input weights compiled from a `ParseNCCircuit F n`. -/
def compileInWeightAux {F : Type*} [Semiring F] {n : Nat} (C : ParseNCCircuit F n) :
    (k : Nat) → k < C.size → Fin n → F
  | k, hk, x => match C.gate ⟨k, hk⟩ with
      | .zero => 0
      | .var i => if i = x then 1 else 0
      | .smul c a => c * compileInWeightAux C a.val (Nat.lt_trans a.isLt hk) x
      | .add a b =>
          compileInWeightAux C a.val (Nat.lt_trans a.isLt hk) x +
          compileInWeightAux C b.val (Nat.lt_trans b.isLt hk) x
      | .mul _ _ => 0

/-- Recursive linear-combination multiplication weights compiled from a `ParseNCCircuit F n`. -/
def compileMulWeightAux {F : Type*} [Semiring F] {n : Nat} (C : ParseNCCircuit F n) :
    (k : Nat) → k < C.size → Fin C.size → Fin C.size → F
  | k, hk, u, w => match C.gate ⟨k, hk⟩ with
      | .zero => 0
      | .var _ => 0
      | .smul c a => c * compileMulWeightAux C a.val (Nat.lt_trans a.isLt hk) u w
      | .add a b =>
          compileMulWeightAux C a.val (Nat.lt_trans a.isLt hk) u w +
          compileMulWeightAux C b.val (Nat.lt_trans b.isLt hk) u w
      | .mul a b => if u.val = a.val ∧ w.val = b.val then 1 else 0

private theorem compileMulWeightAux_acyclic {F : Type*} [Semiring F] {n : Nat}
    (C : ParseNCCircuit F n) :
    ∀ (k : Nat) (hk : k < C.size) (u w : Fin C.size),
      compileMulWeightAux C k hk u w ≠ 0 → u.val < k ∧ w.val < k := by
  intro k; induction k using Nat.strong_induction_on with | h k ih =>
    intro hk u w hne
    rw [compileMulWeightAux] at hne
    cases hg : C.gate ⟨k, hk⟩ with
    | zero => rw [hg] at hne; exact absurd rfl hne
    | var _ => rw [hg] at hne; exact absurd rfl hne
    | smul c a =>
        rw [hg] at hne; dsimp only at hne
        have hnz : compileMulWeightAux C a.val (Nat.lt_trans a.isLt hk) u w ≠ 0 :=
          fun h0 => hne (by rw [h0, mul_zero])
        have ⟨hu, hw⟩ := ih a.val a.isLt (Nat.lt_trans a.isLt hk) u w hnz
        exact ⟨Nat.lt_trans hu a.isLt, Nat.lt_trans hw a.isLt⟩
    | add a b =>
        rw [hg] at hne; dsimp only at hne
        by_cases ha : compileMulWeightAux C a.val (Nat.lt_trans a.isLt hk) u w = 0
        · have hb : compileMulWeightAux C b.val (Nat.lt_trans b.isLt hk) u w ≠ 0 :=
            fun h0 => hne (by rw [ha, h0, add_zero])
          have ⟨hu, hw⟩ := ih b.val b.isLt (Nat.lt_trans b.isLt hk) u w hb
          exact ⟨Nat.lt_trans hu b.isLt, Nat.lt_trans hw b.isLt⟩
        · have ⟨hu, hw⟩ := ih a.val a.isLt (Nat.lt_trans a.isLt hk) u w ha
          exact ⟨Nat.lt_trans hu a.isLt, Nat.lt_trans hw a.isLt⟩
    | mul a b =>
        rw [hg] at hne; dsimp only at hne; split_ifs at hne with h
        · exact ⟨h.1.symm ▸ a.isLt, h.2.symm ▸ b.isLt⟩
        · exact absurd rfl hne

/-- Size-preserving compiler from `PNP.RestrictedParseTreeNCCircuitPITCore.ParseNCCircuit F n` to
`NonAssocCircuit F (Fin n)`. -/
def compileParseNCCircuit {F : Type*} [Semiring F] {n : Nat} (C : ParseNCCircuit F n) :
    NonAssocCircuit F (Fin n) where
  size := C.size
  inWeight v x := compileInWeightAux C v.val v.isLt x
  mulWeight v u w := compileMulWeightAux C v.val v.isLt u w
  outWeight v := if v = C.out then 1 else 0
  acyclic v u w h := compileMulWeightAux_acyclic C v.val v.isLt u w h

/-- Compiled circuit gate evaluation exactly matches `ncCoeff t.yield (C.evalShapeGate v t.shape)`. -/
theorem compileParseNCCircuit_evalGate {F : Type*} [CommSemiring F] {n : Nat}
    (C : ParseNCCircuit F n) (t : LabelTree (Fin n)) (v : Fin C.size) :
    (compileParseNCCircuit C).evalGate v t = ncCoeff t.yield (C.evalShapeGate v t.shape) := by
  induction t generalizing v with
  | leaf x =>
      rcases v with ⟨k, hk⟩
      have haux : ∀ m (hm : m < C.size),
          compileInWeightAux C m hm x = ncCoeff [x] (C.evalShapeAux m hm .leaf) := by
        intro m; induction m using Nat.strong_induction_on with | h m ih =>
          intro hm; rw [compileInWeightAux, ParseNCCircuit.evalShapeAux]
          cases hg : C.gate ⟨m, hm⟩ with
          | zero => simp
          | var i => simp [ncVar, ncCoeff_ncMonomial]
          | smul c a =>
              simp only [ncCoeff_smul]; rw [ih a.val a.isLt (Nat.lt_trans a.isLt hm)]
          | add a b =>
              simp only [ncCoeff_add]
              rw [ih a.val a.isLt (Nat.lt_trans a.isLt hm), ih b.val b.isLt (Nat.lt_trans b.isLt hm)]
          | mul _ _ => simp
      exact haux k hk
  | node t₁ t₂ ih₁ ih₂ =>
      rcases v with ⟨k, hk⟩
      have haux : ∀ m (hm : m < C.size),
          (∑ u : Fin C.size, ∑ w : Fin C.size,
              compileMulWeightAux C m hm u w *
              (compileParseNCCircuit C).evalGate u t₁ *
              (compileParseNCCircuit C).evalGate w t₂) =
            ncCoeff (t₁.yield ++ t₂.yield) (C.evalShapeAux m hm (.node t₁.shape t₂.shape)) := by
        intro m; induction m using Nat.strong_induction_on with | h m ih =>
          intro hm; rw [ParseNCCircuit.evalShapeAux]
          cases hg : C.gate ⟨m, hm⟩ with
          | zero =>
              simp only [ncCoeff_zero]
              exact Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun w _ => by
                rw [compileMulWeightAux, hg]; simp
          | var i =>
              simp only [reduceCtorEq, ↓reduceIte, ncCoeff_zero]
              exact Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun w _ => by
                rw [compileMulWeightAux, hg]; simp
          | smul c a =>
              simp only [ncCoeff_smul]
              rw [← ih a.val a.isLt (Nat.lt_trans a.isLt hm)]
              rw [Finset.mul_sum]; congr 1; funext u
              rw [Finset.mul_sum]; congr 1; funext w
              rw [compileMulWeightAux, hg]; ring
          | add a b =>
              simp only [ncCoeff_add]
              rw [← ih a.val a.isLt (Nat.lt_trans a.isLt hm),
                  ← ih b.val b.isLt (Nat.lt_trans b.isLt hm), ← Finset.sum_add_distrib]
              congr 1; funext u; rw [← Finset.sum_add_distrib]
              congr 1; funext w; rw [compileMulWeightAux, hg]; ring
          | mul a b =>
              let a' : Fin C.size := ⟨a.val, Nat.lt_trans a.isLt hm⟩
              let b' : Fin C.size := ⟨b.val, Nat.lt_trans b.isLt hm⟩
              have hsum : (∑ u : Fin C.size, ∑ w : Fin C.size,
                  compileMulWeightAux C m hm u w *
                  (compileParseNCCircuit C).evalGate u t₁ *
                  (compileParseNCCircuit C).evalGate w t₂) =
                  (compileParseNCCircuit C).evalGate a' t₁ *
                  (compileParseNCCircuit C).evalGate b' t₂ := by
                rw [Finset.sum_eq_single a']
                · rw [Finset.sum_eq_single b']
                  · rw [compileMulWeightAux, hg]; simp [a', b']
                  · intro w _ hw; rw [compileMulWeightAux, hg]
                    simp [show w.val ≠ b.val from fun h => hw (Fin.ext h)]
                  · intro h; exact absurd (Finset.mem_univ _) h
                · intro u _ hu; exact Finset.sum_eq_zero fun w _ => by
                    rw [compileMulWeightAux, hg]
                    simp [show u.val ≠ a.val from fun h => hu (Fin.ext h)]
                · intro h; exact absurd (Finset.mem_univ _) h
              rw [hsum, ih₁ a', ih₂ b']
              exact (ncCoeff_mul_of_isHomog (C.evalShapeGate_spec a' t₁.shape).1
                (C.evalShapeGate_spec b' t₂.shape).1
                (by rw [t₁.yield_length, t₁.shape_deg])
                (by rw [t₂.yield_length, t₂.shape_deg])).symm
      exact haux k hk

/-- Compiled circuit output evaluation equals `ncCoeff t.yield (C.evalShapeGate C.out t.shape)`. -/
theorem compileParseNCCircuit_evalOut {F : Type*} [CommSemiring F] {n : Nat}
    (C : ParseNCCircuit F n) (t : LabelTree (Fin n)) :
    (compileParseNCCircuit C).evalOut t = ncCoeff t.yield (C.evalShapeGate C.out t.shape) := by
  simp only [NonAssocCircuit.evalOut, compileParseNCCircuit]
  rw [Finset.sum_eq_single C.out]
  · simp only [↓reduceIte, one_mul]; exact compileParseNCCircuit_evalGate C t C.out
  · intro v _ hv; simp [hv]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ## Section 2: Symmetric-Difference Distance `setDist` & FLOS '20 Lemma 9 -/

/-- Distance up to complementation between two subsets `A, B ⊆ Fin d`:
`setDist A B := min |A Δ B| |Aᶜ Δ B|` (FLOS '20 Section 3.1). -/
def setDist {d : Nat} (A B : Finset (Fin d)) : Nat :=
  min (symmDiff A B).card (symmDiff Aᶜ B).card

/-- `symmDiff Aᶜ B = (symmDiff A B)ᶜ`. -/
theorem symmDiff_compl_left {d : Nat} (A B : Finset (Fin d)) :
    symmDiff Aᶜ B = (symmDiff A B)ᶜ := by
  ext x; simp only [Finset.mem_symmDiff, Finset.mem_compl]; tauto

/-- `setDist` is symmetric: `setDist A B = setDist B A`. -/
theorem setDist_comm {d : Nat} (A B : Finset (Fin d)) : setDist A B = setDist B A := by
  unfold setDist
  have h1 : symmDiff A B = symmDiff B A := symmDiff_comm A B
  have h2 : symmDiff Aᶜ B = symmDiff Bᶜ A := by
    rw [symmDiff_compl_left, symmDiff_compl_left, symmDiff_comm]
  rw [h1, h2]

/-- `setDist` is invariant under complementing the first argument. -/
theorem setDist_compl_left {d : Nat} (A B : Finset (Fin d)) : setDist Aᶜ B = setDist A B := by
  simp [setDist, min_comm]

/-- `setDist` is invariant under complementing the second argument. -/
theorem setDist_compl_right {d : Nat} (A B : Finset (Fin d)) : setDist A Bᶜ = setDist A B := by
  rw [setDist_comm, setDist_compl_left, setDist_comm]

/-- `setDist A A = 0`. -/
@[simp] theorem setDist_self {d : Nat} (A : Finset (Fin d)) : setDist A A = 0 := by
  simp [setDist]

/-- `setDist A Aᶜ = 0`. -/
@[simp] theorem setDist_compl_self {d : Nat} (A : Finset (Fin d)) : setDist A Aᶜ = 0 := by
  rw [setDist_compl_right, setDist_self]

/-- Complementing the column subset `A` transposes `partDerivMat f A`, preserving its rank. -/
theorem partDerivMat_compl_rank {F : Type*} [Field F] {d : Nat} {X : Type} [Fintype X]
    (f : (Fin d → X) → F) (A : Finset (Fin d)) :
    (partDerivMat f Aᶜ).rank = (partDerivMat f A).rank := by
  let e1 : ({ i : Fin d // i ∉ Aᶜ } → X) ≃ ({ i : Fin d // i ∈ A } → X) :=
    { toFun := fun u i => u ⟨i.1, by simp [i.2]⟩
      invFun := fun v i => v ⟨i.1, by simpa using i.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e2 : ({ i : Fin d // i ∈ Aᶜ } → X) ≃ ({ i : Fin d // i ∉ A } → X) :=
    { toFun := fun v i => v ⟨i.1, Finset.mem_compl.mpr i.2⟩
      invFun := fun u i => u ⟨i.1, Finset.mem_compl.mp i.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hsub : partDerivMat f Aᶜ = (partDerivMat f A)ᵀ.submatrix e1 e2 := by
    ext u v
    simp only [partDerivMat, Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.of_apply]
    congr 1; funext i
    by_cases hi : i ∈ A
    · have hi' : i ∉ Aᶜ := by simpa using hi
      simp [interleave, hi, hi', e1]
    · have hi' : i ∈ Aᶜ := by simpa using hi
      simp [interleave, hi, hi', e2]
  rw [hsub, matrix_rank_submatrix_equiv, Matrix.rank_transpose]

/-- Single-element insertion rank bound: inserting `x ∉ B` multiplies partial-derivative rank by
at most `Fintype.card X`. -/
theorem partDerivMat_rank_le_insert {F : Type*} [Field F] {d : Nat} {X : Type} [Fintype X]
    (f : (Fin d → X) → F) (B : Finset (Fin d)) (x : Fin d) (hx : x ∉ B) :
    (partDerivMat f (insert x B)).rank ≤ Fintype.card X * (partDerivMat f B).rank := by
  classical
  let B' := insert x B
  have hx' : x ∈ B' := Finset.mem_insert_self x B
  let Ma (a : X) : Matrix ({ i : Fin d // i ∉ B' } → X) ({ i : Fin d // i ∈ B' } → X) F :=
    Matrix.of fun u v => if v ⟨x, hx'⟩ = a then partDerivMat f B' u v else 0
  have hsum : partDerivMat f B' = ∑ a : X, Ma a := by
    ext u v; rw [Matrix.sum_apply, Finset.sum_eq_single (v ⟨x, hx'⟩)]
    · simp [Ma]
    · intro a _ ha; simp [Ma, ha.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hMa_le : ∀ a : X, (Ma a).rank ≤ (partDerivMat f B).rank := by
    intro a
    let Pa : ({ i : Fin d // i ∉ B' } → X) → ({ i : Fin d // i ∉ B } → X) := fun u i =>
      if hix : i.1 = x then a
      else u ⟨i.1, fun hm => by
        rcases Finset.mem_insert.mp hm with rfl | hb
        · exact hix rfl
        · exact i.2 hb⟩
    let Q : ({ i : Fin d // i ∈ B' } → X) → ({ i : Fin d // i ∈ B } → X) := fun v i =>
      v ⟨i.1, Finset.mem_insert_of_mem i.2⟩
    let Da : Matrix ({ i : Fin d // i ∈ B' } → X) ({ i : Fin d // i ∈ B' } → X) F :=
      Matrix.of fun v₁ v₂ => if v₁ = v₂ ∧ v₁ ⟨x, hx'⟩ = a then 1 else 0
    have hfac : Ma a = ((partDerivMat f B).submatrix Pa Q) * Da := by
      ext u v
      simp only [Ma, Matrix.of_apply, Matrix.mul_apply, Matrix.submatrix_apply, Da]
      rw [Finset.sum_eq_single v]
      · by_cases hva : v ⟨x, hx'⟩ = a
        · simp only [hva, ↓reduceIte, and_self, mul_one, partDerivMat, Matrix.of_apply]
          congr 1; funext i
          by_cases hix : i = x
          · subst hix; simp [interleave, hx', hx, Pa, hva]
          · by_cases hiB : i ∈ B
            · have hiB' : i ∈ B' := Finset.mem_insert_of_mem hiB
              simp [interleave, hiB, hiB', Q]
            · have hiB' : i ∉ B' := fun hm => (Finset.mem_insert.mp hm).elim hix hiB
              simp [interleave, hiB, hiB', Pa, hix]
        · simp [hva]
      · intro v' _ hv'; simp [hv']
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hfac]
    exact (Matrix.rank_mul_le_left _ _).trans (matrix_rank_submatrix_le _ _ _)
  rw [hsum]
  calc (∑ a : X, Ma a).rank ≤ ∑ a : X, (Ma a).rank := matrix_rank_finset_sum_le Finset.univ Ma
    _ ≤ ∑ _a : X, (partDerivMat f B).rank := Finset.sum_le_sum fun a _ => hMa_le a
    _ = Fintype.card X * (partDerivMat f B).rank := by simp

/-- Single-element erasure rank bound: erasing `x ∈ B` multiplies partial-derivative rank by at
most `Fintype.card X`. -/
theorem partDerivMat_rank_le_erase {F : Type*} [Field F] {d : Nat} {X : Type} [Fintype X]
    (f : (Fin d → X) → F) (B : Finset (Fin d)) (x : Fin d) (hx : x ∈ B) :
    (partDerivMat f (B.erase x)).rank ≤ Fintype.card X * (partDerivMat f B).rank := by
  have heq : (B.erase x)ᶜ = insert x Bᶜ := by
    ext i; simp only [Finset.mem_compl, Finset.mem_erase, Finset.mem_insert]; tauto
  rw [← partDerivMat_compl_rank f (B.erase x), heq, ← partDerivMat_compl_rank f B]
  exact partDerivMat_rank_le_insert f Bᶜ x (by simpa using hx)

/-- Symmetric-difference induction step for Lemma 9. -/
theorem partDerivMat_rank_le_symmDiff {F : Type*} [Field F] {d : Nat} {X : Type} [Fintype X]
    (f : (Fin d → X) → F) (A B : Finset (Fin d)) :
    (partDerivMat f A).rank ≤ (Fintype.card X) ^ (symmDiff A B).card * (partDerivMat f B).rank := by
  classical
  generalize hk : (symmDiff A B).card = k
  induction k generalizing A with
  | zero =>
      have hAB : A = B := symmDiff_eq_bot.mp (Finset.card_eq_zero.mp hk)
      subst hAB; simp
  | succ k ih =>
      have hne : (symmDiff A B).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨x, hx⟩ := hne
      rw [Finset.mem_symmDiff] at hx
      rcases hx with ⟨hxA, hxB⟩ | ⟨hxB, hxA⟩
      · have hA : A = insert x (A.erase x) := (Finset.insert_erase hxA).symm
        have hsd : symmDiff (A.erase x) B = (symmDiff A B).erase x := by
          ext y; simp only [Finset.mem_symmDiff, Finset.mem_erase]; by_cases hy : y = x
          · subst hy; simp [hxA, hxB]
          · simp [hy]
        have hcard : (symmDiff (A.erase x) B).card = k := by
          rw [hsd, Finset.card_erase_of_mem (Finset.mem_symmDiff.mpr (Or.inl ⟨hxA, hxB⟩)), hk]; rfl
        calc (partDerivMat f A).rank = (partDerivMat f (insert x (A.erase x))).rank := by rw [← hA]
          _ ≤ Fintype.card X * (partDerivMat f (A.erase x)).rank :=
              partDerivMat_rank_le_insert f (A.erase x) x (Finset.notMem_erase x A)
          _ ≤ Fintype.card X * ((Fintype.card X) ^ k * (partDerivMat f B).rank) :=
              Nat.mul_le_mul_left _ (ih (A.erase x) hcard)
          _ = (Fintype.card X) ^ (k + 1) * (partDerivMat f B).rank := by rw [pow_succ', Nat.mul_assoc]
      · have hA : A = (insert x A).erase x := (Finset.erase_insert hxA).symm
        have hsd : symmDiff (insert x A) B = (symmDiff A B).erase x := by
          ext y; simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_erase]; by_cases hy : y = x
          · subst hy; simp [hxA, hxB]
          · simp [hy]
        have hcard : (symmDiff (insert x A) B).card = k := by
          rw [hsd, Finset.card_erase_of_mem (Finset.mem_symmDiff.mpr (Or.inr ⟨hxB, hxA⟩)), hk]; rfl
        calc (partDerivMat f A).rank = (partDerivMat f ((insert x A).erase x)).rank := by rw [← hA]
          _ ≤ Fintype.card X * (partDerivMat f (insert x A)).rank :=
              partDerivMat_rank_le_erase f (insert x A) x (Finset.mem_insert_self x A)
          _ ≤ Fintype.card X * ((Fintype.card X) ^ k * (partDerivMat f B).rank) :=
              Nat.mul_le_mul_left _ (ih (insert x A) hcard)
          _ = (Fintype.card X) ^ (k + 1) * (partDerivMat f B).rank := by rw [pow_succ', Nat.mul_assoc]

/-- **FLOS '20 Lemma 9 (`flos20_lemma9_partDeriv_dist_le`):**
Over every field `F`, for any two subsets `A, B ⊆ Fin d` and any polynomial `f : (Fin d → X) → F`,
`(partDerivMat f A).rank ≤ (Fintype.card X) ^ setDist A B * (partDerivMat f B).rank`. -/
theorem flos20_lemma9_partDeriv_dist_le {F : Type*} [Field F] {d : Nat} {X : Type} [Fintype X]
    (f : (Fin d → X) → F) (A B : Finset (Fin d)) :
    (partDerivMat f A).rank ≤ (Fintype.card X) ^ setDist A B * (partDerivMat f B).rank := by
  unfold setDist
  by_cases h : (symmDiff A B).card ≤ (symmDiff Aᶜ B).card
  · rw [min_eq_left h]; exact partDerivMat_rank_le_symmDiff f A B
  · rw [min_eq_right (Nat.le_of_not_le h), ← partDerivMat_compl_rank f A]
    exact partDerivMat_rank_le_symmDiff f Aᶜ B

/-! ## Section 3: Non-Commutative Parse-Tree & Global Interval Decompositions (Thms 12–13, Lemma 28) -/

/-- Non-empty contiguous interval `[p.1, p.2)` inside `Fin d`. -/
abbrev Interval (d : Nat) : Type := { p : Nat × Nat // p.1 < p.2 ∧ p.2 ≤ d }

/-- Length `p.2 - p.1` of an `Interval d`. -/
def Interval.len {d : Nat} (I : Interval d) : Nat := I.1.2 - I.1.1

/-- Finset of indices in `Fin d` belonging to `I : Interval d`. -/
def Interval.toFinset {d : Nat} (I : Interval d) : Finset (Fin d) :=
  intervalFinset d I.1.1 I.len

/-- Membership characterization for `I.toFinset`: `i ∈ I.toFinset ↔ I.1.1 ≤ i.val ∧ i.val < I.1.2`. -/
theorem mem_interval_toFinset {d : Nat} {I : Interval d} {i : Fin d} :
    i ∈ I.toFinset ↔ I.1.1 ≤ i.val ∧ i.val < I.1.2 := by
  change i ∈ Finset.univ.filter (fun j : Fin d => I.1.1 ≤ j.val ∧ j.val < I.1.1 + (I.1.2 - I.1.1)) ↔ _
  rw [Finset.mem_filter]
  have hlt := I.2.1
  constructor
  · rintro ⟨_, h1, h2⟩; exact ⟨h1, by omega⟩
  · rintro ⟨h1, h2⟩; exact ⟨Finset.mem_univ _, h1, by omega⟩

-- `Fintype` instance for `Interval d`.
noncomputable instance fintypeInterval (d : Nat) : Fintype (Interval d) :=
  Fintype.ofFinset (((Finset.range (d + 1)) ×ˢ (Finset.range (d + 1))).filter
      fun p => p.1 < p.2 ∧ p.2 ≤ d) fun p => by
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨fun h => h.2, fun ⟨h1, h2⟩ => ⟨⟨by omega, by omega⟩, h1, h2⟩⟩

/-- At most `d ^ 2` non-empty contiguous intervals exist in `Fin d`. -/
theorem card_interval_le_sq (d : Nat) : Fintype.card (Interval d) ≤ d ^ 2 := by
  let g : Interval d → Fin d × Fin d := fun I => (⟨I.1.1, by omega⟩, ⟨I.1.2 - 1, by omega⟩)
  have hinj : Function.Injective g := fun a b h => by
    have h1 := congrArg Fin.val (Prod.mk.inj h).1
    have h2 := congrArg Fin.val (Prod.mk.inj h).2
    dsimp only [g] at h1 h2
    exact Subtype.ext (Prod.ext h1 (by have := a.2.1; have := b.2.1; omega))
  calc Fintype.card (Interval d) ≤ Fintype.card (Fin d × Fin d) := Fintype.card_le_of_injective g hinj
    _ = d ^ 2 := by simp [sq]

/-- All endpoint intervals `(a, b)` spanned by nodes of `s : ParseShape` shifted by `off`. -/
def shapeIntervalsAt : ParseShape → Nat → Finset (Nat × Nat)
  | .leaf, off => {(off, off + 1)}
  | .node l r, off =>
      insert (off, off + l.deg + r.deg)
        (shapeIntervalsAt l off ∪ shapeIntervalsAt r (off + l.deg))

/-- Exact characterization of `shapeIntervalsAt s off`: `p ∈ shapeIntervalsAt s off` iff some
node decomposition `r.plug s₀ = s` spans `[off + r.leftDeg, off + r.leftDeg + s₀.deg)`. -/
theorem mem_shapeIntervalsAt_iff :
    ∀ {s : ParseShape} {off : Nat} {p : Nat × Nat},
      p ∈ shapeIntervalsAt s off ↔
        ∃ (r : TopShapeCtxt) (s₀ : ParseShape),
          r.plug s₀ = s ∧ p.1 = off + r.leftDeg ∧ p.2 = off + r.leftDeg + s₀.deg
  | .leaf, off, ⟨a, b⟩ => by
      simp only [shapeIntervalsAt, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨.hole, .leaf, rfl, rfl, rfl⟩
      · rintro ⟨r, s₀, hplug, rfl, rfl⟩
        cases r with
        | hole => cases hplug; exact ⟨rfl, rfl⟩
        | left _ _ => simp [TopShapeCtxt.plug] at hplug
        | right _ _ => simp [TopShapeCtxt.plug] at hplug
  | .node l r, off, ⟨a, b⟩ => by
      simp only [shapeIntervalsAt, Finset.mem_insert, Finset.mem_union, Prod.mk.injEq,
        mem_shapeIntervalsAt_iff]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨c, s₀, hplug, rfl, rfl⟩ | ⟨c, s₀, hplug, rfl, rfl⟩)
        · exact ⟨.hole, .node l r, rfl, rfl, by simp [TopShapeCtxt.leftDeg, ParseShape.deg, Nat.add_assoc]⟩
        · exact ⟨.left c r, s₀, by simp [TopShapeCtxt.plug, hplug], rfl, rfl⟩
        · exact ⟨.right l c, s₀, by simp [TopShapeCtxt.plug, hplug],
            by simp [TopShapeCtxt.leftDeg, Nat.add_assoc],
            by simp [TopShapeCtxt.leftDeg, Nat.add_assoc]⟩
      · rintro ⟨c, s₀, hplug, rfl, rfl⟩
        cases c with
        | hole =>
            subst hplug
            exact Or.inl ⟨rfl, by simp [TopShapeCtxt.leftDeg, ParseShape.deg, Nat.add_assoc]⟩
        | left c' r' =>
            obtain ⟨h1, h2⟩ := ParseShape.node.inj hplug; subst h2
            exact Or.inr (Or.inl ⟨c', s₀, h1, rfl, rfl⟩)
        | right l' c' =>
            obtain ⟨h1, h2⟩ := ParseShape.node.inj hplug; subst h1
            exact Or.inr (Or.inr ⟨c', s₀, h2, by simp [TopShapeCtxt.leftDeg, Nat.add_assoc],
              by simp [TopShapeCtxt.leftDeg, Nat.add_assoc]⟩)

/-- Every `(a, b) ∈ shapeIntervalsAt s off` satisfies `off ≤ a < b ≤ off + s.deg`. -/
theorem shapeIntervalsAt_bounds {s : ParseShape} {off a b : Nat}
    (h : (a, b) ∈ shapeIntervalsAt s off) : off ≤ a ∧ a < b ∧ b ≤ off + s.deg := by
  obtain ⟨r, s₀, hplug, rfl, rfl⟩ := mem_shapeIntervalsAt_iff.mp h
  have h1 := s₀.one_le_deg; have h2 := r.plug_deg s₀; rw [hplug] at h2; omega

/-- All endpoint intervals spanned by nodes of context `r` when a shape of degree `m` is plugged
into its hole at offset `off` (independent of the internal structure of the plugged shape). -/
def ctxtIntervalsAt : TopShapeCtxt → Nat → Nat → Finset (Nat × Nat)
  | .hole, off, m => {(off, off + m)}
  | .left c s, off, m =>
      insert (off, off + c.leftDeg + m + c.rightDeg + s.deg)
        (ctxtIntervalsAt c off m ∪ shapeIntervalsAt s (off + c.leftDeg + m + c.rightDeg))
  | .right s c, off, m =>
      insert (off, off + s.deg + c.leftDeg + m + c.rightDeg)
        (shapeIntervalsAt s off ∪ ctxtIntervalsAt c (off + s.deg) m)

/-- Key independence identity for Lemma 28: intervals of `r.plug s₀` split cleanly into context
intervals (depending only on `r` and `s₀.deg`) and subtree intervals (depending only on `s₀` and
`r.leftDeg`). -/
theorem shapeIntervalsAt_plug (r : TopShapeCtxt) (s₀ : ParseShape) (off : Nat) :
    shapeIntervalsAt (r.plug s₀) off =
      ctxtIntervalsAt r off s₀.deg ∪ shapeIntervalsAt s₀ (off + r.leftDeg) := by
  induction r generalizing off with
  | hole =>
      simp only [TopShapeCtxt.plug, ctxtIntervalsAt, TopShapeCtxt.leftDeg, Nat.add_zero]
      have hroot : (off, off + s₀.deg) ∈ shapeIntervalsAt s₀ off :=
        mem_shapeIntervalsAt_iff.mpr ⟨.hole, s₀, rfl, rfl, rfl⟩
      ext p; simp only [Finset.mem_union, Finset.mem_singleton]
      exact ⟨Or.inr, fun h => h.elim (fun heq => heq ▸ hroot) id⟩
  | left c s ih =>
      simp only [TopShapeCtxt.plug, shapeIntervalsAt, ctxtIntervalsAt, TopShapeCtxt.leftDeg,
        ih off, c.plug_deg s₀]
      have h1 : off + (c.leftDeg + s₀.deg + c.rightDeg) + s.deg =
          off + c.leftDeg + s₀.deg + c.rightDeg + s.deg := by omega
      have h2 : off + (c.leftDeg + s₀.deg + c.rightDeg) =
          off + c.leftDeg + s₀.deg + c.rightDeg := by omega
      rw [h1, h2]
      ext p; simp only [Finset.mem_insert, Finset.mem_union]; tauto
  | right s c ih =>
      simp only [TopShapeCtxt.plug, shapeIntervalsAt, ctxtIntervalsAt, TopShapeCtxt.leftDeg,
        ih (off + s.deg), c.plug_deg s₀]
      have h1 : off + s.deg + (c.leftDeg + s₀.deg + c.rightDeg) =
          off + s.deg + c.leftDeg + s₀.deg + c.rightDeg := by omega
      have h2 : off + s.deg + c.leftDeg = off + (s.deg + c.leftDeg) := by omega
      rw [h1, h2]
      ext p; simp only [Finset.mem_insert, Finset.mem_union]; tauto

/-- Uniqueness of node decomposition `(r, s₀)` realizing a fixed leaf interval `[a, a + m)`:
no two distinct nodes of a binary tree cover the exact same leaf interval. -/
theorem plug_unique_of_interval :
    ∀ {r₁ r₂ : TopShapeCtxt} {s₁ s₂ : ParseShape},
      r₁.plug s₁ = r₂.plug s₂ → r₁.leftDeg = r₂.leftDeg → s₁.deg = s₂.deg →
      r₁ = r₂ ∧ s₁ = s₂
  | .hole, .hole, _, _, hplug, _, _ => ⟨rfl, hplug⟩
  | .hole, .left c₂ r₂, s₁, s₂, hplug, _, hs => by
      exfalso; have hd := congrArg ParseShape.deg hplug
      simp only [TopShapeCtxt.plug, ParseShape.deg, c₂.plug_deg s₂] at hd
      have := r₂.one_le_deg; omega
  | .hole, .right l₂ c₂, s₁, s₂, hplug, _, hs => by
      exfalso; have hd := congrArg ParseShape.deg hplug
      simp only [TopShapeCtxt.plug, ParseShape.deg, c₂.plug_deg s₂] at hd
      have := l₂.one_le_deg; omega
  | .left c₁ r₁, .hole, s₁, s₂, hplug, _, hs => by
      exfalso; have hd := congrArg ParseShape.deg hplug
      simp only [TopShapeCtxt.plug, ParseShape.deg, c₁.plug_deg s₁] at hd
      have := r₁.one_le_deg; omega
  | .right l₁ c₁, .hole, s₁, s₂, hplug, _, hs => by
      exfalso; have hd := congrArg ParseShape.deg hplug
      simp only [TopShapeCtxt.plug, ParseShape.deg, c₁.plug_deg s₁] at hd
      have := l₁.one_le_deg; omega
  | .left c₁ r₁, .left c₂ r₂, s₁, s₂, hplug, hld, hs => by
      obtain ⟨hl, hr⟩ := ParseShape.node.inj hplug
      obtain ⟨hc, hs'⟩ := plug_unique_of_interval hl hld hs
      exact ⟨congrArg₂ TopShapeCtxt.left hc hr, hs'⟩
  | .left c₁ r₁, .right l₂ c₂, s₁, s₂, hplug, hld, _ => by
      exfalso; obtain ⟨hl, _⟩ := ParseShape.node.inj hplug
      have hd := congrArg ParseShape.deg hl; rw [c₁.plug_deg s₁] at hd
      simp only [TopShapeCtxt.leftDeg] at hld; have := s₁.one_le_deg; omega
  | .right l₁ c₁, .left c₂ r₂, s₁, s₂, hplug, hld, _ => by
      exfalso; obtain ⟨hl, _⟩ := ParseShape.node.inj hplug
      have hd := congrArg ParseShape.deg hl; rw [c₂.plug_deg s₂] at hd
      simp only [TopShapeCtxt.leftDeg] at hld; have := s₂.one_le_deg; omega
  | .right l₁ c₁, .right l₂ c₂, s₁, s₂, hplug, hld, hs => by
      obtain ⟨hl, hr⟩ := ParseShape.node.inj hplug
      simp only [TopShapeCtxt.leftDeg, hl] at hld
      obtain ⟨hc, hs'⟩ := plug_unique_of_interval hr (by omega) hs
      exact ⟨congrArg₂ TopShapeCtxt.right hl hc, hs'⟩

/-- Associative degree-`d` slice of a non-associative polynomial `f` restricted to parse shape `s`. -/
def shapeWordPoly {F : Type*} {X : Type} {d : Nat}
    (s : ParseShapeDeg d) (f : LabelTree X → F) : (Fin d → X) → F :=
  fun w => f (fillShape s.1 fun i => w ⟨i.val, Nat.lt_of_lt_of_eq i.isLt s.2⟩)

/-- Associative projection `assocProj d f` summing `f` over all degree-`d` parse shapes with a
given leaf word `w : Fin d → X`. -/
noncomputable def assocProj {F : Type*} [CommSemiring F] {X : Type}
    (d : Nat) (f : LabelTree X → F) : (Fin d → X) → F :=
  fun w => ∑ s : ParseShapeDeg d, shapeWordPoly s f w

/-- Set of degree-`d` parse trees appearing with a nonzero coefficient in `f : LabelTree X → F`. -/
noncomputable def parseTrees {F : Type*} [Zero F] {X : Type} [Fintype X]
    (d : Nat) (f : LabelTree X → F) : Finset (ParseShapeDeg d) := by
  classical
  exact Finset.univ.filter fun s => ∃ w : Fin d → X, shapeWordPoly s f w ≠ 0

/-- Membership characterization for `parseTrees d f`. -/
theorem mem_parseTrees {F : Type*} [Zero F] {X : Type} [Fintype X] {d : Nat}
    {f : LabelTree X → F} {s : ParseShapeDeg d} :
    s ∈ parseTrees d f ↔ ∃ w : Fin d → X, shapeWordPoly s f w ≠ 0 := by
  classical
  simp only [parseTrees, Finset.mem_filter, Finset.mem_univ, true_and]

/-- `assocProj d f w` equals the sum of `shapeWordPoly s f w` restricted to `parseTrees d f`. -/
theorem assocProj_eq_sum_parseTrees {F : Type*} [CommSemiring F] {X : Type} [Fintype X]
    (d : Nat) (f : LabelTree X → F) (w : Fin d → X) :
    assocProj d f w = ∑ s ∈ parseTrees d f, shapeWordPoly s f w := by
  classical
  unfold assocProj parseTrees
  symm; apply Finset.sum_subset (Finset.filter_subset _ _)
  intro s _ hns; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_not] at hns
  exact hns w

/-- Exact bridge: `assocProj d (compileParseNCCircuit C).evalOut = ofNCPoly d C.evalOut` and every
parse tree in `parseTrees d` belongs to `C.parseSet C.out`. -/
theorem compileParseNCCircuit_assocProj {F : Type*} [CommSemiring F] {n : Nat}
    (C : ParseNCCircuit F n) (d : Nat) :
    assocProj d (compileParseNCCircuit C).evalOut = ofNCPoly d C.evalOut ∧
    (parseTrees d (compileParseNCCircuit C).evalOut).card ≤ (C.parseSet C.out).card := by
  classical
  constructor
  · funext w
    simp only [assocProj, shapeWordPoly, ofNCPoly, ParseNCCircuit.evalOut,
      C.evalGate_eq_sum_parseSet C.out, ncCoeff_sum,
      compileParseNCCircuit_evalOut, fillShape_yield, fillShape_shape]
    have hofFn : ∀ s : ParseShapeDeg d,
        List.ofFn (fun i : Fin s.1.deg => w ⟨i.val, Nat.lt_of_lt_of_eq i.isLt s.2⟩) = List.ofFn w := by
      intro s; apply List.ext_getElem (by simp [s.2]) fun i _ _ => by simp
    simp_rw [hofFn]
    have h1 : (∑ s : ParseShapeDeg d, ncCoeff (List.ofFn w) (C.evalShapeGate C.out s.1)) =
        ∑ s ∈ (C.parseSet C.out).filter (fun s => s.deg = d),
          ncCoeff (List.ofFn w) (C.evalShapeGate C.out s) := by
      let S := Finset.univ.filter fun s : ParseShapeDeg d => s.1 ∈ C.parseSet C.out
      rw [← Finset.sum_subset (Finset.subset_univ S) (fun s _ hns => by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hns
        rw [(C.evalShapeGate_spec C.out s.1).2 hns, ncCoeff_zero])]
      refine Finset.sum_nbij (fun s : ParseShapeDeg d => s.1) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro s hs; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hs
        exact Finset.mem_filter.mpr ⟨hs, s.2⟩
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro s hs; simp only [Finset.mem_coe, Finset.mem_filter] at hs
        exact ⟨⟨s, hs.2⟩, by simp [S, hs.1], rfl⟩
    rw [h1]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro s hs hns
    have hne : s.deg ≠ d := fun heq => hns (Finset.mem_filter.mpr ⟨hs, heq⟩)
    by_contra hnz
    have hlen := (C.evalShapeGate_spec C.out s).1 (List.ofFn w) hnz
    rw [List.length_ofFn] at hlen; exact hne hlen.symm
  · let g : ParseShapeDeg d → ParseShape := Subtype.val
    have hinj : Function.Injective g := fun _ _ h => Subtype.ext h
    have hsub : (parseTrees d (compileParseNCCircuit C).evalOut).image g ⊆ C.parseSet C.out := by
      intro s hs; obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hs
      simp only [parseTrees, Finset.mem_filter, Finset.mem_univ, true_and, shapeWordPoly,
        compileParseNCCircuit_evalOut, fillShape_shape] at hs'
      obtain ⟨w, hw⟩ := hs'
      by_contra hnot
      rw [(C.evalShapeGate_spec C.out s'.1).2 hnot, ncCoeff_zero] at hw
      exact hw rfl
    calc (parseTrees d (compileParseNCCircuit C).evalOut).card
        = ((parseTrees d (compileParseNCCircuit C).evalOut).image g).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (C.parseSet C.out).card := Finset.card_le_card hsub

/-- Non-empty finset of `Interval d`s spanned by a shape `s` of degree `d`. -/
noncomputable def shapeIntervals {d : Nat} (s : ParseShapeDeg d) : Finset (Interval d) :=
  Finset.univ.filter fun I => I.1 ∈ shapeIntervalsAt s.1 0

/-- `shapeIntervals s` is always nonempty when `1 ≤ d` (it contains the root interval `[0, d)`). -/
theorem shapeIntervals_nonempty {d : Nat} (hd : 1 ≤ d) (s : ParseShapeDeg d) :
    (shapeIntervals s).Nonempty := by
  refine ⟨⟨(0, d), by omega, le_refl d⟩, ?_⟩
  simp only [shapeIntervals, Finset.mem_filter, Finset.mem_univ, true_and, mem_shapeIntervalsAt_iff]
  exact ⟨.hole, s.1, rfl, rfl, by simp [TopShapeCtxt.leftDeg, s.2]⟩

/-- Minimum `setDist` between `A : Finset (Fin d)` and any interval spanned by `s : ParseShapeDeg d`. -/
noncomputable def shapeDist {d : Nat} (A : Finset (Fin d)) (s : ParseShapeDeg d) : Nat :=
  if h : (shapeIntervals s).Nonempty then
    (shapeIntervals s).inf' h fun I => setDist A I.toFinset
  else 0

/-- `shapeDist A s ≤ δ` iff some interval `I ∈ shapeIntervals s` satisfies `setDist A I.toFinset ≤ δ`
(when `1 ≤ d`). -/
theorem shapeDist_le_iff {d : Nat} (hd : 1 ≤ d) (A : Finset (Fin d)) (s : ParseShapeDeg d) (δ : Nat) :
    shapeDist A s ≤ δ ↔ ∃ I ∈ shapeIntervals s, setDist A I.toFinset ≤ δ := by
  have hne := shapeIntervals_nonempty hd s
  simp only [shapeDist, hne, ↓reduceDIte, Finset.inf'_le_iff]

/-- Single-shape submatrix inequality: for any `s : ParseShapeDeg d` and `I ∈ shapeIntervals s`,
`(partDerivMat (shapeWordPoly s f) I.toFinset).rank ≤ (hankelMat d f).rank`. -/
theorem partDerivMat_shapeWordPoly_rank_le {F : Type*} [Field F] {X : Type} [Fintype X] {d : Nat}
    (f : LabelTree X → F) (s : ParseShapeDeg d) (I : Interval d) (hI : I ∈ shapeIntervals s) :
    (partDerivMat (shapeWordPoly s f) I.toFinset).rank ≤ (hankelMat d f).rank := by
  simp only [shapeIntervals, Finset.mem_filter, Finset.mem_univ, true_and, mem_shapeIntervalsAt_iff] at hI
  obtain ⟨r, s₀, hplug, ha, hb⟩ := hI
  have hrL : r.leftDeg = I.1.1 := by omega
  have hs0 : s₀.deg = I.len := by simp only [Interval.len]; omega
  have hrR : r.rightDeg = d - I.1.2 := by
    have := r.plug_deg s₀; rw [hplug, s.2] at this; have := I.2.1; have := I.2.2; omega
  have hrdeg : r.deg ≤ d := by
    have := r.deg_eq; have := r.plug_deg s₀; have := s₀.one_le_deg; rw [hplug, s.2] at *; omega
  have hs0le : s₀.deg ≤ d := by
    have := r.plug_deg s₀; rw [hplug, s.2] at this; omega
  let rowMap : ({ i : Fin d // i ∉ I.toFinset } → X) → LabelCtxtLe X d := fun u =>
    ⟨fillCtxt r
      (fun j => u ⟨⟨j.val, by have := I.2.2; omega⟩,
        fun hm => by have := mem_interval_toFinset.mp hm; dsimp only at this; omega⟩)
      (fun j => u ⟨⟨I.1.2 + j.val, by have := I.2.2; omega⟩,
        fun hm => by have := mem_interval_toFinset.mp hm; dsimp only at this; omega⟩),
      by rw [← LabelCtxt.shape_deg, fillCtxt_shape]; exact hrdeg⟩
  let colMap : ({ i : Fin d // i ∈ I.toFinset } → X) → LabelTreeLe X d := fun v =>
    ⟨fillShape s₀ (fun j => v ⟨⟨I.1.1 + j.val, by have := I.2.1; have := I.2.2; omega⟩,
      mem_interval_toFinset.mpr ⟨by dsimp only; omega, by have := I.2.1; dsimp only; omega⟩⟩),
      by rw [fillShape_deg]; exact hs0le⟩
  have hsub : partDerivMat (shapeWordPoly s f) I.toFinset = (hankelMat d f).submatrix rowMap colMap := by
    ext u v
    simp only [partDerivMat, Matrix.submatrix_apply, hankelMat, Matrix.of_apply, shapeWordPoly,
      rowMap, colMap, fillCtxt_plug_fillShape]
    congr 1; apply LabelTree.eq_of_shape_yield
    · simp [fillShape_shape, hplug]
    · rw [fillShape_yield, fillShape_yield]
      apply List.ext_getElem
      · simp only [List.length_ofFn, hplug]
      · intro i hi1 hi2
        rw [List.length_ofFn] at hi1 hi2
        rw [List.getElem_ofFn, List.getElem_ofFn]
        dsimp only [interleave, concat3Word]
        by_cases h1 : i < r.leftDeg
        · have hnot : (⟨i, by rw [← s.2]; exact hi1⟩ : Fin d) ∉ I.toFinset :=
            fun hm => by have := mem_interval_toFinset.mp hm; dsimp only at this; omega
          simp [h1, hnot]
        · by_cases h2 : i < r.leftDeg + s₀.deg
          · have hmem : (⟨i, by rw [← s.2]; exact hi1⟩ : Fin d) ∈ I.toFinset :=
              mem_interval_toFinset.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩
            simp only [h1, h2, hmem, ↓reduceDIte]; congr 1; apply Subtype.ext; apply Fin.ext; dsimp only; omega
          · have hnot : (⟨i, by rw [← s.2]; exact hi1⟩ : Fin d) ∉ I.toFinset :=
              fun hm => by have := mem_interval_toFinset.mp hm; dsimp only at this; omega
            simp only [h1, h2, hnot, ↓reduceDIte]; congr 1; apply Subtype.ext; apply Fin.ext; dsimp only; omega
  rw [hsub]; exact matrix_rank_submatrix_le _ _ _

/-- **FLOS '20 Theorem 12 (`flos20_thm12_noncomm_parse_tree_rank_le`):**
Over every field `F`, if every degree-`d` parse tree of a non-associative circuit `C` spans an
interval at distance at most `δ` from `A : Finset (Fin d)`, then
`(partDerivMat (assocProj d C.evalOut) A).rank ≤ (parseTrees d C.evalOut).card * (Fintype.card X)^δ * C.size`. -/
theorem flos20_thm12_noncomm_parse_tree_rank_le {F : Type*} [Field F] {X : Type} [Fintype X]
    {d : Nat} (hd : 1 ≤ d) (C : NonAssocCircuit F X) (A : Finset (Fin d)) (δ : Nat)
    (hdist : ∀ s ∈ parseTrees d C.evalOut, shapeDist A s ≤ δ) :
    (partDerivMat (assocProj d C.evalOut) A).rank ≤
      (parseTrees d C.evalOut).card * (Fintype.card X) ^ δ * C.size := by
  have hsum : partDerivMat (assocProj d C.evalOut) A =
      ∑ s ∈ parseTrees d C.evalOut, partDerivMat (shapeWordPoly s C.evalOut) A := by
    ext u v; rw [Matrix.sum_apply]; exact assocProj_eq_sum_parseTrees d C.evalOut _
  rw [hsum]
  calc (∑ s ∈ parseTrees d C.evalOut, partDerivMat (shapeWordPoly s C.evalOut) A).rank
      ≤ ∑ s ∈ parseTrees d C.evalOut, (partDerivMat (shapeWordPoly s C.evalOut) A).rank :=
        matrix_rank_finset_sum_le _ _
    _ ≤ ∑ _s ∈ parseTrees d C.evalOut, (Fintype.card X) ^ δ * C.size := by
        refine Finset.sum_le_sum fun s hs => ?_
        obtain ⟨I, hI, hle⟩ := (shapeDist_le_iff hd A s δ).mp (hdist s hs)
        calc (partDerivMat (shapeWordPoly s C.evalOut) A).rank
            ≤ (Fintype.card X) ^ setDist A I.toFinset *
                (partDerivMat (shapeWordPoly s C.evalOut) I.toFinset).rank :=
              flos20_lemma9_partDeriv_dist_le _ A I.toFinset
          _ ≤ (Fintype.card X) ^ δ * (hankelMat d C.evalOut).rank := by
              by_cases hX0 : Fintype.card X = 0
              · exfalso; have hne : (shapeWordPoly s C.evalOut) ≠ 0 := by
                  simp only [parseTrees, Finset.mem_filter, Finset.mem_univ, true_and] at hs
                  obtain ⟨w, hw⟩ := hs; exact fun h0 => hw (congrFun h0 w)
                have hX : IsEmpty X := Fintype.card_eq_zero_iff.mp hX0
                have h0 : Fin d → X := fun _ => False.elim (by
                  simp only [parseTrees, Finset.mem_filter, Finset.mem_univ, true_and] at hs
                  obtain ⟨w, _⟩ := hs; exact hX.false (w ⟨0, hd⟩))
                exact False.elim (hX.false (h0 ⟨0, hd⟩))
              · exact Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hX0) hle)
                  (partDerivMat_shapeWordPoly_rank_le C.evalOut s I hI)
          _ ≤ (Fintype.card X) ^ δ * C.size :=
              Nat.mul_le_mul_left _ (flos20_thm5_noncomm_lb d C)
    _ = (parseTrees d C.evalOut).card * (Fintype.card X) ^ δ * C.size := by
        rw [Finset.sum_const, smul_eq_mul, Nat.mul_assoc]

/-- Unique minimum-key interval spanned by `s : ParseShapeDeg d` for an injective `key : Interval d → Nat`. -/
noncomputable def minKeyInterval {d : Nat} (hd : 1 ≤ d) (key : Interval d → Nat)
    (s : ParseShapeDeg d) : Interval d :=
  Classical.choose (Finset.exists_min_image (shapeIntervals s) key (shapeIntervals_nonempty hd s))

/-- Specification of `minKeyInterval`: it belongs to `shapeIntervals s` and minimizes `key`. -/
theorem minKeyInterval_spec {d : Nat} (hd : 1 ≤ d) (key : Interval d → Nat) (s : ParseShapeDeg d) :
    minKeyInterval hd key s ∈ shapeIntervals s ∧
    ∀ J ∈ shapeIntervals s, key (minKeyInterval hd key s) ≤ key J :=
  Classical.choose_spec (Finset.exists_min_image (shapeIntervals s) key (shapeIntervals_nonempty hd s))

/-- Partial associative sum `f_I` over all degree-`d` shapes whose minimum-key interval equals `I`. -/
noncomputable def intervalGroupPoly {F : Type*} [CommSemiring F] {X : Type} {d : Nat} (hd : 1 ≤ d)
    (key : Interval d → Nat) (f : LabelTree X → F) (I : Interval d) : (Fin d → X) → F :=
  fun w => ∑ s ∈ Finset.univ.filter (fun s : ParseShapeDeg d => minKeyInterval hd key s = I),
    shapeWordPoly s f w

/-- **FLOS '20 Lemma 28 (`flos20_lemma28_interval_hankel_rank_le`):**
For any injective ordering `key : Interval d → Nat` and any interval `I : Interval d`, the
grouped partial-derivative matrix `partDerivMat (intervalGroupPoly hd key f I) I.toFinset` factors
as `L * hankelMat d f * R` (summing rows in `C_I` and columns in `T_I`), so its rank is at most
`(hankelMat d f).rank`. -/
theorem flos20_lemma28_interval_hankel_rank_le {F : Type*} [Field F] {X : Type} [Fintype X]
    {d : Nat} (hd : 1 ≤ d) (key : Interval d → Nat) (hkey : Function.Injective key)
    (f : LabelTree X → F) (I : Interval d) :
    (partDerivMat (intervalGroupPoly hd key f I) I.toFinset).rank ≤ (hankelMat d f).rank := by
  classical
  let CI : Finset (TopShapeCtxtDeg (d + 1 - I.len)) := Finset.univ.filter fun r =>
    r.1.leftDeg = I.1.1 ∧ r.1.rightDeg = d - I.1.2 ∧
    ∀ J : Interval d, J.1 ∈ ctxtIntervalsAt r.1 0 I.len → key I ≤ key J
  let TI : Finset (ParseShapeDeg I.len) := Finset.univ.filter fun s₀ =>
    ∀ J : Interval d, J.1 ∈ shapeIntervalsAt s₀.1 I.1.1 → key I ≤ key J
  let SI : Finset (ParseShapeDeg d) := Finset.univ.filter fun s => minKeyInterval hd key s = I
  have hSI_bij : ∀ (p : TopShapeCtxtDeg (d + 1 - I.len) × ParseShapeDeg I.len),
      p ∈ CI ×ˢ TI → (p.1.1.plug p.2.1).deg = d := by
    rintro ⟨r, s₀⟩ hp
    simp only [Finset.mem_product, CI, TI, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [r.1.plug_deg s₀.1, hp.1.1, hp.1.2.1, s₀.2]; simp only [Interval.len]; have := I.2.1; have := I.2.2; omega
  let plugShape (p : TopShapeCtxtDeg (d + 1 - I.len) × ParseShapeDeg I.len) : ParseShape :=
    p.1.1.plug p.2.1
  have hplug_mem : ∀ p ∈ CI ×ˢ TI, ∃ hs : (plugShape p).deg = d, ⟨plugShape p, hs⟩ ∈ SI := by
    intro p hp
    have hdeg := hSI_bij p hp
    refine ⟨hdeg, ?_⟩
    simp only [Finset.mem_product, CI, TI, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [SI, Finset.mem_filter, Finset.mem_univ, true_and]
    have hI_in : I ∈ shapeIntervals ⟨plugShape p, hdeg⟩ := by
      simp only [shapeIntervals, Finset.mem_filter, Finset.mem_univ, true_and, mem_shapeIntervalsAt_iff]
      exact ⟨p.1.1, p.2.1, rfl, by simp [hp.1.1], by simp [hp.1.1, p.2.2, Interval.len]; have := I.2.1; omega⟩
    have hspec := minKeyInterval_spec hd key ⟨plugShape p, hdeg⟩
    have hle1 : key (minKeyInterval hd key ⟨plugShape p, hdeg⟩) ≤ key I := hspec.2 I hI_in
    have hle2 : key I ≤ key (minKeyInterval hd key ⟨plugShape p, hdeg⟩) := by
      have hm := hspec.1
      simp only [shapeIntervals, Finset.mem_filter, Finset.mem_univ, true_and, plugShape,
        shapeIntervalsAt_plug, Finset.mem_union, p.2.2, hp.1.1, Nat.zero_add] at hm
      rcases hm with hc | ht
      · exact hp.1.2.2 _ hc
      · exact hp.2 _ ht
    exact hkey (le_antisymm hle1 hle2)
  let cOf (r : TopShapeCtxtDeg (d + 1 - I.len)) (hrL : r.1.leftDeg = I.1.1)
      (hrR : r.1.rightDeg = d - I.1.2) (u : { i : Fin d // i ∉ I.toFinset } → X) : LabelCtxtLe X d :=
    ⟨fillCtxt r.1
      (fun j => u ⟨⟨j.val, by have := I.2.2; omega⟩,
        fun hm => by have := mem_interval_toFinset.mp hm; dsimp only at this; omega⟩)
      (fun j => u ⟨⟨I.1.2 + j.val, by have := I.2.2; omega⟩,
        fun hm => by have := mem_interval_toFinset.mp hm; dsimp only at this; omega⟩),
      by rw [← LabelCtxt.shape_deg, fillCtxt_shape, r.2]; simp only [Interval.len]; have := I.2.1; have := I.2.2; omega⟩
  let tOf (s₀ : ParseShapeDeg I.len) (v : { i : Fin d // i ∈ I.toFinset } → X) : LabelTreeLe X d :=
    ⟨fillShape s₀.1 (fun j => v ⟨⟨I.1.1 + j.val, by
        have := I.2.1; have := I.2.2; have := s₀.2; simp only [Interval.len] at this; omega⟩,
      mem_interval_toFinset.mpr ⟨by dsimp only; omega, by
        have := I.2.1; have := s₀.2; simp only [Interval.len] at this; dsimp only; omega⟩⟩),
      by rw [fillShape_deg, s₀.2]; simp only [Interval.len]; have := I.2.2; omega⟩
  let L : Matrix ({ i : Fin d // i ∉ I.toFinset } → X) (LabelCtxtLe X d) F :=
    Matrix.of fun u c =>
      if ∃ r ∈ CI, ∃ (hrL : r.1.leftDeg = I.1.1) (hrR : r.1.rightDeg = d - I.1.2), c = cOf r hrL hrR u
      then 1 else 0
  let R : Matrix (LabelTreeLe X d) ({ i : Fin d // i ∈ I.toFinset } → X) F :=
    Matrix.of fun t v => if ∃ s₀ ∈ TI, t = tOf s₀ v then 1 else 0
  have hfac : partDerivMat (intervalGroupPoly hd key f I) I.toFinset = L * hankelMat d f * R := by
    ext u v
    simp only [partDerivMat, Matrix.of_apply, intervalGroupPoly, Matrix.mul_apply, hankelMat]
    let fR (r : { r : TopShapeCtxtDeg (d + 1 - I.len) // r ∈ CI }) : LabelCtxtLe X d :=
      cOf r.1 (Finset.mem_filter.mp r.2).2.1 (Finset.mem_filter.mp r.2).2.2.1 u
    let fC (s₀ : { s₀ : ParseShapeDeg I.len // s₀ ∈ TI }) : LabelTreeLe X d := tOf s₀.1 v
    have hLsum : ∀ t : LabelTreeLe X d,
        (∑ c : LabelCtxtLe X d, L u c * f (c.1.plug t.1)) =
          ∑ r ∈ CI.attach, f ((fR r).1.plug t.1) := by
      intro t
      have hsub : (Finset.univ.filter fun c : LabelCtxtLe X d =>
          ∃ r ∈ CI, ∃ (hrL : r.1.leftDeg = I.1.1) (hrR : r.1.rightDeg = d - I.1.2), c = cOf r hrL hrR u) =
          CI.attach.image fR := by
        ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach]
        exact ⟨fun ⟨r, hr, _, _, hc⟩ => ⟨⟨r, hr⟩, hc.symm⟩,
          fun ⟨⟨r, hr⟩, hc⟩ => ⟨r, hr, (Finset.mem_filter.mp hr).2.1, (Finset.mem_filter.mp hr).2.2.1, hc.symm⟩⟩
      calc (∑ c : LabelCtxtLe X d, L u c * f (c.1.plug t.1))
          = ∑ c ∈ Finset.univ.filter (fun c => ∃ r ∈ CI,
              ∃ (hrL : r.1.leftDeg = I.1.1) (hrR : r.1.rightDeg = d - I.1.2), c = cOf r hrL hrR u),
              f (c.1.plug t.1) := by
            rw [Finset.sum_filter]; congr 1; funext c; dsimp only [L, Matrix.of_apply]
            split_ifs <;> simp
        _ = ∑ c ∈ CI.attach.image fR, f (c.1.plug t.1) := by rw [hsub]
        _ = ∑ r ∈ CI.attach, f ((fR r).1.plug t.1) :=
            Finset.sum_image fun a _ b _ h => Subtype.ext (Subtype.ext (by
              have hsh := congrArg (fun x : LabelCtxtLe X d => x.1.shape) h
              simpa [fR, cOf, fillCtxt_shape] using hsh))
    have hRsum : (∑ t : LabelTreeLe X d, (∑ c : LabelCtxtLe X d, L u c * f (c.1.plug t.1)) * R t v) =
        ∑ p ∈ CI.attach ×ˢ TI.attach, f ((fR p.1).1.plug (fC p.2).1) := by
      have hsub : (Finset.univ.filter fun t : LabelTreeLe X d => ∃ s₀ ∈ TI, t = tOf s₀ v) =
          TI.attach.image fC := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach]
        exact ⟨fun ⟨s₀, hs₀, ht⟩ => ⟨⟨s₀, hs₀⟩, ht.symm⟩, fun ⟨⟨s₀, hs₀⟩, ht⟩ => ⟨s₀, hs₀, ht.symm⟩⟩
      calc (∑ t : LabelTreeLe X d, (∑ c : LabelCtxtLe X d, L u c * f (c.1.plug t.1)) * R t v)
          = ∑ t ∈ Finset.univ.filter (fun t => ∃ s₀ ∈ TI, t = tOf s₀ v),
              ∑ c : LabelCtxtLe X d, L u c * f (c.1.plug t.1) := by
            rw [Finset.sum_filter]; congr 1; funext t; dsimp only [R, Matrix.of_apply]
            split_ifs <;> simp
        _ = ∑ t ∈ TI.attach.image fC, ∑ c : LabelCtxtLe X d, L u c * f (c.1.plug t.1) := by rw [hsub]
        _ = ∑ s₀ ∈ TI.attach, ∑ c : LabelCtxtLe X d, L u c * f (c.1.plug (fC s₀).1) :=
            Finset.sum_image fun a _ b _ h => Subtype.ext (Subtype.ext (by
              have hsh := congrArg (fun x : LabelTreeLe X d => x.1.shape) h
              simpa [fC, tOf, fillShape_shape] using hsh))
        _ = ∑ s₀ ∈ TI.attach, ∑ r ∈ CI.attach, f ((fR r).1.plug (fC s₀).1) :=
            Finset.sum_congr rfl fun s₀ _ => hLsum (fC s₀)
        _ = ∑ r ∈ CI.attach, ∑ s₀ ∈ TI.attach, f ((fR r).1.plug (fC s₀).1) := Finset.sum_comm
        _ = ∑ p ∈ CI.attach ×ˢ TI.attach, f ((fR p.1).1.plug (fC p.2).1) :=
            (Finset.sum_product' CI.attach TI.attach fun r s₀ => f ((fR r).1.plug (fC s₀).1)).symm
    rw [hRsum]
    symm
    let Φ : { r : TopShapeCtxtDeg (d + 1 - I.len) // r ∈ CI } ×
        { s₀ : ParseShapeDeg I.len // s₀ ∈ TI } → ParseShapeDeg d := fun p =>
      ⟨p.1.1.1.plug p.2.1.1, hSI_bij (p.1.1, p.2.1) (Finset.mem_product.mpr ⟨p.1.2, p.2.2⟩)⟩
    refine Finset.sum_nbij Φ ?_ ?_ ?_ ?_
    · intro p _
      have ⟨hs, hmem⟩ := hplug_mem (p.1.1, p.2.1) (Finset.mem_product.mpr ⟨p.1.2, p.2.2⟩)
      exact hmem
    · intro p₁ _ p₂ _ hEq
      have hplug : p₁.1.1.1.plug p₁.2.1.1 = p₂.1.1.1.plug p₂.2.1.1 := congrArg Subtype.val hEq
      have hld1 := (Finset.mem_filter.mp p₁.1.2).2.1
      have hld2 := (Finset.mem_filter.mp p₂.1.2).2.1
      obtain ⟨hr, hs⟩ := plug_unique_of_interval hplug (hld1.trans hld2.symm)
        (p₁.2.1.2.trans p₂.2.1.2.symm)
      exact Prod.ext (Subtype.ext (Subtype.ext hr)) (Subtype.ext (Subtype.ext hs))
    · intro s hs
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      have hspec := minKeyInterval_spec hd key s
      rw [hs] at hspec
      have hIin := hspec.1
      simp only [shapeIntervals, Finset.mem_filter, Finset.mem_univ, true_and, mem_shapeIntervalsAt_iff] at hIin
      obtain ⟨r, s₀, hplug, ha, hb⟩ := hIin
      have hrL : r.leftDeg = I.1.1 := by omega
      have hs0 : s₀.deg = I.len := by simp only [Interval.len]; omega
      have hrR : r.rightDeg = d - I.1.2 := by
        have := r.plug_deg s₀; rw [hplug, s.2] at this; have := I.2.1; have := I.2.2; omega
      have hrdeg : r.deg = d + 1 - I.len := by
        have := r.deg_eq; simp only [Interval.len]; have := I.2.1; have := I.2.2; omega
      have hplug_int := shapeIntervalsAt_plug r s₀ 0
      rw [hplug, hrL, hs0, Nat.zero_add] at hplug_int
      have hrCI : (⟨r, hrdeg⟩ : TopShapeCtxtDeg (d + 1 - I.len)) ∈ CI := by
        simp only [CI, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hrL, hrR, fun J hJ => hspec.2 J ?_⟩
        simp only [shapeIntervals, Finset.mem_filter, Finset.mem_univ, true_and, hplug_int,
          Finset.mem_union]; exact Or.inl hJ
      have hsTI : (⟨s₀, hs0⟩ : ParseShapeDeg I.len) ∈ TI := by
        simp only [TI, Finset.mem_filter, Finset.mem_univ, true_and]
        refine fun J hJ => hspec.2 J ?_
        simp only [shapeIntervals, Finset.mem_filter, Finset.mem_univ, true_and, hplug_int,
          Finset.mem_union]; exact Or.inr hJ
      exact ⟨(⟨⟨r, hrdeg⟩, hrCI⟩, ⟨⟨s₀, hs0⟩, hsTI⟩), Finset.mem_coe.mpr (Finset.mem_product.mpr
        ⟨Finset.mem_attach _ _, Finset.mem_attach _ _⟩), Subtype.ext hplug⟩
    · intro p _
      dsimp only [shapeWordPoly, Φ, fR, fC, cOf, tOf]
      rw [fillCtxt_plug_fillShape]
      congr 1; apply LabelTree.eq_of_shape_yield
      · simp [fillShape_shape]
      · rw [fillShape_yield, fillShape_yield]
        apply List.ext_getElem (by simp only [List.length_ofFn]) fun i hi1 hi2 => by
          rw [List.length_ofFn] at hi1 hi2; rw [List.getElem_ofFn, List.getElem_ofFn]
          have hrL := (Finset.mem_filter.mp p.1.2).2.1
          have hs0 := p.2.1.2
          have hpd := hSI_bij (p.1.1, p.2.1) (Finset.mem_product.mpr ⟨p.1.2, p.2.2⟩)
          dsimp only [concat3Word, interleave]
          by_cases h1 : i < p.1.1.1.leftDeg
          · have hnot : (⟨i, by rw [← hpd]; exact hi1⟩ : Fin d) ∉ I.toFinset :=
              fun hm => by have := mem_interval_toFinset.mp hm; dsimp only at this; omega
            simp [h1, hnot]
          · by_cases h2 : i < p.1.1.1.leftDeg + p.2.1.1.deg
            · have hmem : (⟨i, by rw [← hpd]; exact hi1⟩ : Fin d) ∈ I.toFinset :=
                mem_interval_toFinset.mpr ⟨by dsimp only; omega, by
                  simp only [Interval.len] at hs0; dsimp only; omega⟩
              simp only [h1, h2, hmem, ↓reduceDIte]
              congr 1; apply Subtype.ext; apply Fin.ext; dsimp only; omega
            · have hnot : (⟨i, by rw [← hpd]; exact hi1⟩ : Fin d) ∉ I.toFinset :=
                fun hm => by
                  have hmi := mem_interval_toFinset.mp hm
                  simp only [Interval.len] at hs0; have := I.2.1; dsimp only at hmi; omega
              simp only [h1, h2, hnot, ↓reduceDIte]
              congr 1; apply Subtype.ext; apply Fin.ext
              simp only [Interval.len] at hs0; have := I.2.1; dsimp only; omega
  rw [hfac]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- **FLOS '20 Theorem 13 (`flos20_thm13_noncomm_global_rank_le`):**
Over every field `F`, if every degree-`d` parse tree of a non-associative circuit `C` spans an
interval at distance at most `δ` from `A : Finset (Fin d)`, then (independent of `|PT(C)|`!)
`(partDerivMat (assocProj d C.evalOut) A).rank ≤ d ^ 2 * (Fintype.card X) ^ δ * C.size`. -/
theorem flos20_thm13_noncomm_global_rank_le {F : Type*} [Field F] {X : Type} [Fintype X]
    {d : Nat} (hd : 1 ≤ d) (C : NonAssocCircuit F X) (A : Finset (Fin d)) (δ : Nat)
    (hdist : ∀ s ∈ parseTrees d C.evalOut, shapeDist A s ≤ δ) :
    (partDerivMat (assocProj d C.evalOut) A).rank ≤ d ^ 2 * (Fintype.card X) ^ δ * C.size := by
  classical
  by_cases hX0 : Fintype.card X = 0
  · have _ : IsEmpty X := Fintype.card_eq_zero_iff.mp hX0
    by_cases hA : A.Nonempty
    · obtain ⟨i, hi⟩ := hA
      have _ : IsEmpty ({ j : Fin d // j ∈ A } → X) := ⟨fun v => ‹IsEmpty X›.false (v ⟨i, hi⟩)⟩
      have hle := Matrix.rank_le_card_width (partDerivMat (assocProj d C.evalOut) A)
      rw [Fintype.card_eq_zero] at hle; exact Nat.le_trans hle (Nat.zero_le _)
    · have hAc : Aᶜ.Nonempty := by
        refine ⟨⟨0, hd⟩, ?_⟩; simp only [Finset.mem_compl]; intro hm; exact hA ⟨⟨0, hd⟩, hm⟩
      obtain ⟨i, hi⟩ := hAc
      have _ : IsEmpty ({ j : Fin d // j ∉ A } → X) := ⟨fun u => ‹IsEmpty X›.false (u ⟨i, by simpa using hi⟩)⟩
      have hle := Matrix.rank_le_card_height (partDerivMat (assocProj d C.evalOut) A)
      rw [Fintype.card_eq_zero] at hle; exact Nat.le_trans hle (Nat.zero_le _)
  have hXpos : 0 < Fintype.card X := Nat.pos_of_ne_zero hX0
  let eInt := Fintype.equivFin (Interval d)
  let M := Fintype.card (Interval d)
  let key : Interval d → Nat := fun I => setDist A I.toFinset * M + (eInt I).val
  have hkey_inj : Function.Injective key := fun I₁ I₂ h => by
    have h1 : (eInt I₁).val < M := (eInt I₁).isLt
    have h2 : (eInt I₂).val < M := (eInt I₂).isLt
    have hmod : (eInt I₁).val = (eInt I₂).val := by
      have hm := congrArg (· % M) h
      simp only [key, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hm
      exact hm
    exact eInt.injective (Fin.ext hmod)
  have hkey_dist : ∀ I₁ I₂ : Interval d, key I₁ ≤ key I₂ → setDist A I₁.toFinset ≤ setDist A I₂.toFinset := by
    intro I₁ I₂ hle; have h1 := (eInt I₁).isLt; have h2 := (eInt I₂).isLt
    dsimp only [key] at hle
    by_contra hgt; push Not at hgt
    have hmul : (setDist A I₂.toFinset + 1) * M ≤ setDist A I₁.toFinset * M := Nat.mul_le_mul_right M hgt
    rw [Nat.add_mul, one_mul] at hmul; omega
  let closeInt : Finset (Interval d) := Finset.univ.filter fun I => setDist A I.toFinset ≤ δ
  have hsum_poly : assocProj d C.evalOut =
      fun w => ∑ I ∈ closeInt, intervalGroupPoly hd key C.evalOut I w := by
    funext w
    rw [assocProj_eq_sum_parseTrees]
    have hmaps : ∀ s ∈ parseTrees d C.evalOut, minKeyInterval hd key s ∈ closeInt := by
      intro s hs
      simp only [closeInt, Finset.mem_filter, Finset.mem_univ, true_and]
      obtain ⟨J, hJ, hJle⟩ := (shapeDist_le_iff hd A s δ).mp (hdist s hs)
      exact (hkey_dist _ _ ((minKeyInterval_spec hd key s).2 J hJ)).trans hJle
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun I _ => ?_
    unfold intervalGroupPoly
    refine Finset.sum_subset (fun s hs => ?_) (fun s hs hns => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢; exact hs.2
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs hns
      have hnot : s ∉ parseTrees d C.evalOut := fun hm => hns ⟨hm, hs⟩
      simp only [parseTrees, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_not] at hnot
      exact hnot w
  have hmat : partDerivMat (assocProj d C.evalOut) A =
      ∑ I ∈ closeInt, partDerivMat (intervalGroupPoly hd key C.evalOut I) A := by
    ext u v; rw [Matrix.sum_apply, hsum_poly]; rfl
  rw [hmat]
  calc (∑ I ∈ closeInt, partDerivMat (intervalGroupPoly hd key C.evalOut I) A).rank
      ≤ ∑ I ∈ closeInt, (partDerivMat (intervalGroupPoly hd key C.evalOut I) A).rank :=
        matrix_rank_finset_sum_le _ _
    _ ≤ ∑ _I ∈ closeInt, (Fintype.card X) ^ δ * C.size := by
        refine Finset.sum_le_sum fun I hI => ?_
        have hIdist : setDist A I.toFinset ≤ δ := (Finset.mem_filter.mp hI).2
        calc (partDerivMat (intervalGroupPoly hd key C.evalOut I) A).rank
            ≤ (Fintype.card X) ^ setDist A I.toFinset *
                (partDerivMat (intervalGroupPoly hd key C.evalOut I) I.toFinset).rank :=
              flos20_lemma9_partDeriv_dist_le _ A I.toFinset
          _ ≤ (Fintype.card X) ^ δ * (hankelMat d C.evalOut).rank :=
              Nat.mul_le_mul (Nat.pow_le_pow_right hXpos hIdist)
                (flos20_lemma28_interval_hankel_rank_le hd key hkey_inj C.evalOut I)
          _ ≤ (Fintype.card X) ^ δ * C.size :=
              Nat.mul_le_mul_left _ (flos20_thm5_noncomm_lb d C)
    _ = closeInt.card * ((Fintype.card X) ^ δ * C.size) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ d ^ 2 * ((Fintype.card X) ^ δ * C.size) :=
        Nat.mul_le_mul_right _ ((Finset.card_le_univ closeInt).trans (card_interval_le_sq d))
    _ = d ^ 2 * (Fintype.card X) ^ δ * C.size := by rw [Nat.mul_assoc]

/-- Direct `ParseNCCircuit` corollary of Theorem 12 (`|PT(C)| * n^δ * C.size`). -/
theorem parseNCCircuit_thm12_rank_le {F : Type*} [Field F] {n d : Nat} (hd : 1 ≤ d)
    (C : ParseNCCircuit F n) (A : Finset (Fin d)) (δ : Nat)
    (hdist : ∀ s : ParseShapeDeg d, s.1 ∈ C.parseSet C.out → shapeDist A s ≤ δ) :
    (partDerivMat (ofNCPoly d C.evalOut) A).rank ≤ (C.parseSet C.out).card * n ^ δ * C.size := by
  have ⟨hproj, hcard⟩ := compileParseNCCircuit_assocProj C d
  rw [← hproj]
  have hle := flos20_thm12_noncomm_parse_tree_rank_le hd (compileParseNCCircuit C) A δ fun s hs => by
    apply hdist s
    obtain ⟨w, hw⟩ := mem_parseTrees.mp hs
    simp only [shapeWordPoly, compileParseNCCircuit_evalOut, fillShape_shape] at hw
    by_contra hnot
    rw [(C.evalShapeGate_spec C.out s.1).2 hnot, ncCoeff_zero] at hw; exact hw rfl
  simp only [Fintype.card_fin, compileParseNCCircuit] at hle
  exact hle.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcard))

/-- Direct `ParseNCCircuit` corollary of Theorem 13 (`d^2 * n^δ * C.size`, independent of `|PT(C)|`!). -/
theorem parseNCCircuit_thm13_rank_le {F : Type*} [Field F] {n d : Nat} (hd : 1 ≤ d)
    (C : ParseNCCircuit F n) (A : Finset (Fin d)) (δ : Nat)
    (hdist : ∀ s : ParseShapeDeg d, s.1 ∈ C.parseSet C.out → shapeDist A s ≤ δ) :
    (partDerivMat (ofNCPoly d C.evalOut) A).rank ≤ d ^ 2 * n ^ δ * C.size := by
  have ⟨hproj, _⟩ := compileParseNCCircuit_assocProj C d
  rw [← hproj]
  have hle := flos20_thm13_noncomm_global_rank_le hd (compileParseNCCircuit C) A δ fun s hs => by
    apply hdist s
    obtain ⟨w, hw⟩ := mem_parseTrees.mp hs
    simp only [shapeWordPoly, compileParseNCCircuit_evalOut, fillShape_shape] at hw
    by_contra hnot
    rw [(C.evalShapeGate_spec C.out s.1).2 hnot, ncCoeff_zero] at hw; exact hw rfl
  simpa only [Fintype.card_fin, compileParseNCCircuit] using hle

/-! ## Section 4: Commutative Set-Multilinear Parse Trees (Thms 15–16, Lemma 29) -/

/-- Set of leaf labels appearing in a `LabelTree (Fin d)`. -/
def treeLabelSet {d : Nat} : LabelTree (Fin d) → Finset (Fin d)
  | .leaf i => {i}
  | .node l r => treeLabelSet l ∪ treeLabelSet r

/-- Every `LabelTree (Fin d)` has nonempty `treeLabelSet`. -/
theorem treeLabelSet_nonempty {d : Nat} : ∀ t : LabelTree (Fin d), (treeLabelSet t).Nonempty
  | .leaf i => ⟨i, Finset.mem_singleton_self i⟩
  | .node l _ => (treeLabelSet_nonempty l).mono Finset.subset_union_left

/-- `treeLabelSet` is invariant under `CommTreeRel`. -/
theorem commTreeRel_labelSet_eq {d : Nat} {t₁ t₂ : LabelTree (Fin d)} (h : CommTreeRel t₁ t₂) :
    treeLabelSet t₁ = treeLabelSet t₂ := by
  induction h with
  | leaf _ => rfl
  | node _ _ ihl ihr => simp [treeLabelSet, ihl, ihr]
  | swap _ _ ih1 ih2 => simp [treeLabelSet, ih1, ih2, Finset.union_comm]

/-- Leaf-label set of a `CommTree (Fin d)`. -/
def commTreeLabelSet {d : Nat} : CommTree (Fin d) → Finset (Fin d) :=
  Quotient.lift treeLabelSet fun _ _ h => commTreeRel_labelSet_eq h

/-- Set of non-hole leaf labels of a `LabelCtxt (Fin d)`. -/
def ctxtLabelSet {d : Nat} : LabelCtxt (Fin d) → Finset (Fin d)
  | .hole => ∅
  | .left c r => ctxtLabelSet c ∪ treeLabelSet r
  | .right l c => treeLabelSet l ∪ ctxtLabelSet c

/-- `ctxtLabelSet` is invariant under `CommCtxtRel`. -/
theorem commCtxtRel_labelSet_eq {d : Nat} {c₁ c₂ : LabelCtxt (Fin d)} (h : CommCtxtRel c₁ c₂) :
    ctxtLabelSet c₁ = ctxtLabelSet c₂ := by
  induction h with
  | hole => rfl
  | ll _ hr ih => simp [ctxtLabelSet, ih, commTreeRel_labelSet_eq hr]
  | lr _ hr ih => simp [ctxtLabelSet, ih, commTreeRel_labelSet_eq hr, Finset.union_comm]
  | rl hl _ ih => simp [ctxtLabelSet, ih, commTreeRel_labelSet_eq hl, Finset.union_comm]
  | rr hl _ ih => simp [ctxtLabelSet, ih, commTreeRel_labelSet_eq hl]

/-- Leaf-label set of a `CommCtxt (Fin d)`. -/
def commCtxtLabelSet {d : Nat} : CommCtxt (Fin d) → Finset (Fin d) :=
  Quotient.lift ctxtLabelSet fun _ _ h => commCtxtRel_labelSet_eq h

/-- Plugging unions `treeLabelSet`. -/
theorem plug_treeLabelSet {d : Nat} (c : LabelCtxt (Fin d)) (t : LabelTree (Fin d)) :
    treeLabelSet (c.plug t) = ctxtLabelSet c ∪ treeLabelSet t := by
  induction c with
  | hole => simp [LabelCtxt.plug, ctxtLabelSet]
  | left c r ih => simp [LabelCtxt.plug, treeLabelSet, ctxtLabelSet, ih,
      Finset.union_assoc, Finset.union_left_comm, Finset.union_comm]
  | right l c ih => simp [LabelCtxt.plug, treeLabelSet, ctxtLabelSet, ih, Finset.union_assoc]

/-- Finset of all subsets `B ⊆ Fin d` spanned by subtrees of `t : LabelTree (Fin d)`. -/
def treeSubLabelSets {d : Nat} : LabelTree (Fin d) → Finset (Finset (Fin d))
  | .leaf i => {{i}}
  | .node l r => insert (treeLabelSet l ∪ treeLabelSet r) (treeSubLabelSets l ∪ treeSubLabelSets r)

/-- `treeSubLabelSets` is invariant under `CommTreeRel`. -/
theorem commTreeRel_subLabelSets_eq {d : Nat} {t₁ t₂ : LabelTree (Fin d)} (h : CommTreeRel t₁ t₂) :
    treeSubLabelSets t₁ = treeSubLabelSets t₂ := by
  induction h with
  | leaf _ => rfl
  | node hl hr ihl ihr =>
      simp [treeSubLabelSets, commTreeRel_labelSet_eq hl, commTreeRel_labelSet_eq hr, ihl, ihr]
  | swap h1 h2 ih1 ih2 =>
      simp [treeSubLabelSets, commTreeRel_labelSet_eq h1, commTreeRel_labelSet_eq h2, ih1, ih2,
        Finset.union_comm]

/-- Subtree-spanned subsets of a `CommTree (Fin d)`. -/
def commSubLabelSets {d : Nat} : CommTree (Fin d) → Finset (Finset (Fin d)) :=
  Quotient.lift treeSubLabelSets fun _ _ h => commTreeRel_subLabelSets_eq h

/-- Exact characterization of `treeSubLabelSets`: `B ∈ treeSubLabelSets t` iff some context
decomposition `c.plug t' = t` has `treeLabelSet t' = B`. -/
theorem mem_treeSubLabelSets_iff {d : Nat} :
    ∀ {t : LabelTree (Fin d)} {B : Finset (Fin d)},
      B ∈ treeSubLabelSets t ↔ ∃ (c : LabelCtxt (Fin d)) (t' : LabelTree (Fin d)),
        c.plug t' = t ∧ treeLabelSet t' = B
  | .leaf i, B => by
      simp only [treeSubLabelSets, Finset.mem_singleton]
      constructor
      · rintro rfl; exact ⟨.hole, .leaf i, rfl, rfl⟩
      · rintro ⟨c, t', hplug, hB⟩; cases c with
        | hole => subst hplug; exact hB.symm
        | left _ _ => simp [LabelCtxt.plug] at hplug
        | right _ _ => simp [LabelCtxt.plug] at hplug
  | .node l r, B => by
      simp only [treeSubLabelSets, Finset.mem_insert, Finset.mem_union, mem_treeSubLabelSets_iff]
      constructor
      · rintro (rfl | ⟨c, t', hplug, hB⟩ | ⟨c, t', hplug, hB⟩)
        · exact ⟨.hole, .node l r, rfl, rfl⟩
        · exact ⟨.left c r, t', by simp [LabelCtxt.plug, hplug], hB⟩
        · exact ⟨.right l c, t', by simp [LabelCtxt.plug, hplug], hB⟩
      · rintro ⟨c, t', hplug, hB⟩; cases c with
        | hole => subst hplug; exact Or.inl hB.symm
        | left c' r' =>
            obtain ⟨h1, h2⟩ := LabelTree.node.inj hplug; subst h2
            exact Or.inr (Or.inl ⟨c', t', h1, hB⟩)
        | right l' c' =>
            obtain ⟨h1, h2⟩ := LabelTree.node.inj hplug; subst h1
            exact Or.inr (Or.inr ⟨c', t', h2, hB⟩)

/-- Every `B ∈ treeSubLabelSets t` is nonempty. -/
theorem treeSubLabelSets_nonempty_mem {d : Nat} {t : LabelTree (Fin d)} {B : Finset (Fin d)}
    (hB : B ∈ treeSubLabelSets t) : B.Nonempty := by
  obtain ⟨_, t', _, rfl⟩ := mem_treeSubLabelSets_iff.mp hB
  exact treeLabelSet_nonempty t'

/-- Subsets spanned by nodes of context `c : LabelCtxt (Fin d)` when a tree with label set `B` is
plugged into its hole (independent of the tree's internal structure). -/
def ctxtSubLabelSets {d : Nat} :
    LabelCtxt (Fin d) → Finset (Fin d) → Finset (Finset (Fin d))
  | .hole, B => {B}
  | .left c r, B => insert (ctxtLabelSet c ∪ B ∪ treeLabelSet r) (ctxtSubLabelSets c B ∪ treeSubLabelSets r)
  | .right l c, B => insert (treeLabelSet l ∪ (ctxtLabelSet c ∪ B)) (treeSubLabelSets l ∪ ctxtSubLabelSets c B)

/-- `ctxtSubLabelSets` is invariant under `CommCtxtRel`. -/
theorem commCtxtRel_ctxtSubLabelSets_eq {d : Nat} {c₁ c₂ : LabelCtxt (Fin d)}
    (h : CommCtxtRel c₁ c₂) (B : Finset (Fin d)) :
    ctxtSubLabelSets c₁ B = ctxtSubLabelSets c₂ B := by
  induction h with
  | hole => rfl
  | ll hc hr ih =>
      simp [ctxtSubLabelSets, commCtxtRel_labelSet_eq hc, commTreeRel_labelSet_eq hr,
        commTreeRel_subLabelSets_eq hr, ih]
  | lr hc hr ih =>
      simp only [ctxtSubLabelSets, commCtxtRel_labelSet_eq hc, commTreeRel_labelSet_eq hr,
        commTreeRel_subLabelSets_eq hr, ih]
      congr 1
      · ext x; simp only [Finset.mem_union]; tauto
      · exact Finset.union_comm _ _
  | rl hl hc ih =>
      simp only [ctxtSubLabelSets, commTreeRel_labelSet_eq hl, commCtxtRel_labelSet_eq hc,
        commTreeRel_subLabelSets_eq hl, ih]
      congr 1
      · ext x; simp only [Finset.mem_union]; tauto
      · exact Finset.union_comm _ _
  | rr hl hc ih =>
      simp [ctxtSubLabelSets, commTreeRel_labelSet_eq hl, commCtxtRel_labelSet_eq hc,
        commTreeRel_subLabelSets_eq hl, ih]

/-- Subsets spanned by a commutative context `γ : CommCtxt (Fin d)` when a `B`-tree is plugged. -/
def commCtxtSubLabelSets {d : Nat} (γ : CommCtxt (Fin d)) (B : Finset (Fin d)) :
    Finset (Finset (Fin d)) :=
  Quotient.lift (fun c => ctxtSubLabelSets c B) (fun _ _ h => commCtxtRel_ctxtSubLabelSets_eq h B) γ

/-- Key independence identity for Lemma 29:
`treeSubLabelSets (c.plug t) = ctxtSubLabelSets c (treeLabelSet t) ∪ treeSubLabelSets t`. -/
theorem treeSubLabelSets_plug {d : Nat} (c : LabelCtxt (Fin d)) (t : LabelTree (Fin d)) :
    treeSubLabelSets (c.plug t) = ctxtSubLabelSets c (treeLabelSet t) ∪ treeSubLabelSets t := by
  induction c with
  | hole =>
      simp only [LabelCtxt.plug, ctxtSubLabelSets]
      have hroot : treeLabelSet t ∈ treeSubLabelSets t := mem_treeSubLabelSets_iff.mpr ⟨.hole, t, rfl, rfl⟩
      ext S; simp only [Finset.mem_union, Finset.mem_singleton]
      exact ⟨Or.inr, fun h => h.elim (fun heq => heq ▸ hroot) id⟩
  | left c r ih =>
      simp only [LabelCtxt.plug, treeSubLabelSets, ctxtSubLabelSets, plug_treeLabelSet c t, ih]
      ext S; simp only [Finset.mem_insert, Finset.mem_union]; tauto
  | right l c ih =>
      simp only [LabelCtxt.plug, treeSubLabelSets, ctxtSubLabelSets, plug_treeLabelSet c t, ih]
      ext S; simp only [Finset.mem_insert, Finset.mem_union]; tauto

/-- Uniqueness of commutative context/subtree decomposition for a fixed nonempty subset `B` under
disjointness (`|Aut| = 1`): if `c₁.plug t₁ ~ c₂.plug t₂` with `treeLabelSet t₁ = treeLabelSet t₂ = B`
disjoint from `ctxtLabelSet c₁, ctxtLabelSet c₂`, then `c₁ ~ c₂` and `t₁ ~ t₂`. -/
theorem comm_plug_unique_of_labelSet {d : Nat} {B : Finset (Fin d)} (hB : B.Nonempty) :
    ∀ {c₁ c₂ : LabelCtxt (Fin d)} {t₁ t₂ : LabelTree (Fin d)},
      CommTreeRel (c₁.plug t₁) (c₂.plug t₂) →
      treeLabelSet t₁ = B → treeLabelSet t₂ = B →
      Disjoint (ctxtLabelSet c₁) B → Disjoint (ctxtLabelSet c₂) B →
      CommCtxtRel c₁ c₂ ∧ CommTreeRel t₁ t₂
  | .hole, .hole, _, _, hrel, _, _, _, _ => ⟨.hole, hrel⟩
  | .hole, .left c₂ r₂, t₁, t₂, hrel, ht1, ht2, _, hd2 => by
      exfalso; have hls := commTreeRel_labelSet_eq hrel
      rw [LabelCtxt.plug, plug_treeLabelSet, ht1, ht2] at hls
      obtain ⟨x, hx⟩ := treeLabelSet_nonempty r₂
      have hx2 : x ∈ ctxtLabelSet (.left c₂ r₂) := Finset.mem_union_right _ hx
      have hxB : x ∈ B := hls ▸ Finset.mem_union_left _ hx2
      exact Finset.disjoint_left.mp hd2 hx2 hxB
  | .hole, .right l₂ c₂, t₁, t₂, hrel, ht1, ht2, _, hd2 => by
      exfalso; have hls := commTreeRel_labelSet_eq hrel
      rw [LabelCtxt.plug, plug_treeLabelSet, ht1, ht2] at hls
      obtain ⟨x, hx⟩ := treeLabelSet_nonempty l₂
      have hx2 : x ∈ ctxtLabelSet (.right l₂ c₂) := Finset.mem_union_left _ hx
      have hxB : x ∈ B := hls ▸ Finset.mem_union_left _ hx2
      exact Finset.disjoint_left.mp hd2 hx2 hxB
  | .left c₁ r₁, .hole, t₁, t₂, hrel, ht1, ht2, hd1, _ => by
      exfalso; have hls := commTreeRel_labelSet_eq hrel
      rw [LabelCtxt.plug, plug_treeLabelSet, ht1, ht2] at hls
      obtain ⟨x, hx⟩ := treeLabelSet_nonempty r₁
      have hx1 : x ∈ ctxtLabelSet (.left c₁ r₁) := Finset.mem_union_right _ hx
      have hxB : x ∈ B := hls ▸ Finset.mem_union_left _ hx1
      exact Finset.disjoint_left.mp hd1 hx1 hxB
  | .right l₁ c₁, .hole, t₁, t₂, hrel, ht1, ht2, hd1, _ => by
      exfalso; have hls := commTreeRel_labelSet_eq hrel
      rw [LabelCtxt.plug, plug_treeLabelSet, ht1, ht2] at hls
      obtain ⟨x, hx⟩ := treeLabelSet_nonempty l₁
      have hx1 : x ∈ ctxtLabelSet (.right l₁ c₁) := Finset.mem_union_left _ hx
      have hxB : x ∈ B := hls ▸ Finset.mem_union_left _ hx1
      exact Finset.disjoint_left.mp hd1 hx1 hxB
  | .left c₁ r₁, .left c₂ r₂, t₁, t₂, hrel, ht1, ht2, hd1, hd2 => by
      have hd1' : Disjoint (ctxtLabelSet c₁) B := Disjoint.mono_left Finset.subset_union_left hd1
      have hd2' : Disjoint (ctxtLabelSet c₂) B := Disjoint.mono_left Finset.subset_union_left hd2
      cases hrel with
      | node hl hr =>
          obtain ⟨hc, ht⟩ := comm_plug_unique_of_labelSet hB hl ht1 ht2 hd1' hd2'
          exact ⟨.ll hc hr, ht⟩
      | swap h1 _ =>
          exfalso; obtain ⟨x, hxB⟩ := hB
          have hx : x ∈ treeLabelSet (c₁.plug t₁) := by rw [plug_treeLabelSet, ht1]; exact Finset.mem_union_right _ hxB
          have hxr2 : x ∈ treeLabelSet r₂ := commTreeRel_labelSet_eq h1 ▸ hx
          exact Finset.disjoint_left.mp hd2 (Finset.mem_union_right _ hxr2) hxB
  | .left c₁ r₁, .right l₂ c₂, t₁, t₂, hrel, ht1, ht2, hd1, hd2 => by
      have hd1' : Disjoint (ctxtLabelSet c₁) B := Disjoint.mono_left Finset.subset_union_left hd1
      have hd2' : Disjoint (ctxtLabelSet c₂) B := Disjoint.mono_left Finset.subset_union_right hd2
      cases hrel with
      | node hl _ =>
          exfalso; obtain ⟨x, hxB⟩ := hB
          have hx : x ∈ treeLabelSet (c₁.plug t₁) := by rw [plug_treeLabelSet, ht1]; exact Finset.mem_union_right _ hxB
          have hxl2 : x ∈ treeLabelSet l₂ := commTreeRel_labelSet_eq hl ▸ hx
          exact Finset.disjoint_left.mp hd2 (Finset.mem_union_left _ hxl2) hxB
      | swap h1 h2 =>
          obtain ⟨hc, ht⟩ := comm_plug_unique_of_labelSet hB h1 ht1 ht2 hd1' hd2'
          exact ⟨.lr hc h2, ht⟩
  | .right l₁ c₁, .left c₂ r₂, t₁, t₂, hrel, ht1, ht2, hd1, hd2 => by
      have hd1' : Disjoint (ctxtLabelSet c₁) B := Disjoint.mono_left Finset.subset_union_right hd1
      have hd2' : Disjoint (ctxtLabelSet c₂) B := Disjoint.mono_left Finset.subset_union_left hd2
      cases hrel with
      | node _ hr =>
          exfalso; obtain ⟨x, hxB⟩ := hB
          have hx : x ∈ treeLabelSet (c₁.plug t₁) := by rw [plug_treeLabelSet, ht1]; exact Finset.mem_union_right _ hxB
          have hxr2 : x ∈ treeLabelSet r₂ := commTreeRel_labelSet_eq hr ▸ hx
          exact Finset.disjoint_left.mp hd2 (Finset.mem_union_right _ hxr2) hxB
      | swap h1 h2 =>
          obtain ⟨hc, ht⟩ := comm_plug_unique_of_labelSet hB h2 ht1 ht2 hd1' hd2'
          exact ⟨.rl h1 hc, ht⟩
  | .right l₁ c₁, .right l₂ c₂, t₁, t₂, hrel, ht1, ht2, hd1, hd2 => by
      have hd1' : Disjoint (ctxtLabelSet c₁) B := Disjoint.mono_left Finset.subset_union_right hd1
      have hd2' : Disjoint (ctxtLabelSet c₂) B := Disjoint.mono_left Finset.subset_union_right hd2
      cases hrel with
      | node hl hr =>
          obtain ⟨hc, ht⟩ := comm_plug_unique_of_labelSet hB hr ht1 ht2 hd1' hd2'
          exact ⟨.rr hl hc, ht⟩
      | swap _ h2 =>
          exfalso; obtain ⟨x, hxB⟩ := hB
          have hx : x ∈ treeLabelSet (c₁.plug t₁) := by rw [plug_treeLabelSet, ht1]; exact Finset.mem_union_right _ hxB
          have hxl2 : x ∈ treeLabelSet l₂ := commTreeRel_labelSet_eq h2 ▸ hx
          exact Finset.disjoint_left.mp hd2 (Finset.mem_union_left _ hxl2) hxB

/-- Fill a `LabelTree (Fin d)` with variable labels `w : Fin d → Fin n` to obtain a
`LabelTree (Fin d × Fin n)`. -/
def fillPartTree {d n : Nat} (w : Fin d → Fin n) : LabelTree (Fin d) → LabelTree (Fin d × Fin n)
  | .leaf i => .leaf (i, w i)
  | .node l r => .node (fillPartTree w l) (fillPartTree w r)

/-- `fillPartTree` preserves degree. -/
@[simp] theorem fillPartTree_deg {d n : Nat} (w : Fin d → Fin n) :
    ∀ t : LabelTree (Fin d), (fillPartTree w t).deg = t.deg
  | .leaf _ => rfl
  | .node l r => by simp [fillPartTree, LabelTree.deg, fillPartTree_deg w l, fillPartTree_deg w r]

/-- `fillPartTree` turns `treeLabelSet` into `partSet`. -/
@[simp] theorem fillPartTree_partSet {d n : Nat} (w : Fin d → Fin n) :
    ∀ t : LabelTree (Fin d), (fillPartTree w t).partSet = treeLabelSet t
  | .leaf _ => rfl
  | .node l r => by simp [fillPartTree, LabelTree.partSet, treeLabelSet,
      fillPartTree_partSet w l, fillPartTree_partSet w r]

/-- `fillPartTree` preserves `CommTreeRel`. -/
theorem fillPartTree_rel {d n : Nat} (w : Fin d → Fin n) {t₁ t₂ : LabelTree (Fin d)}
    (h : CommTreeRel t₁ t₂) : CommTreeRel (fillPartTree w t₁) (fillPartTree w t₂) := by
  induction h with
  | leaf i => exact .leaf (i, w i)
  | node _ _ ihl ihr => exact .node ihl ihr
  | swap _ _ ih1 ih2 => exact .swap ih1 ih2

/-- Strip variable labels from a `LabelTree (Fin d × Fin n)` back to `LabelTree (Fin d)`. -/
def stripVarTree {d n : Nat} : LabelTree (Fin d × Fin n) → LabelTree (Fin d)
  | .leaf p => .leaf p.1
  | .node l r => .node (stripVarTree l) (stripVarTree r)

/-- `stripVarTree` is a left inverse to `fillPartTree w`. -/
@[simp] theorem stripVarTree_fillPartTree {d n : Nat} (w : Fin d → Fin n) :
    ∀ t : LabelTree (Fin d), stripVarTree (fillPartTree w t) = t
  | .leaf _ => rfl
  | .node l r => by simp [fillPartTree, stripVarTree, stripVarTree_fillPartTree w l, stripVarTree_fillPartTree w r]

/-- `stripVarTree` preserves `CommTreeRel`. -/
theorem stripVarTree_rel {d n : Nat} {t₁ t₂ : LabelTree (Fin d × Fin n)} (h : CommTreeRel t₁ t₂) :
    CommTreeRel (stripVarTree t₁) (stripVarTree t₂) := by
  induction h with
  | leaf p => exact .leaf p.1
  | node _ _ ihl ihr => exact .node ihl ihr
  | swap _ _ ih1 ih2 => exact .swap ih1 ih2

/-- Fill a `LabelCtxt (Fin d)` with variable labels `w : Fin d → Fin n`. -/
def fillPartCtxt {d n : Nat} (w : Fin d → Fin n) : LabelCtxt (Fin d) → LabelCtxt (Fin d × Fin n)
  | .hole => .hole
  | .left c r => .left (fillPartCtxt w c) (fillPartTree w r)
  | .right l c => .right (fillPartTree w l) (fillPartCtxt w c)

/-- `fillPartCtxt` preserves degree. -/
@[simp] theorem fillPartCtxt_deg {d n : Nat} (w : Fin d → Fin n) :
    ∀ c : LabelCtxt (Fin d), (fillPartCtxt w c).deg = c.deg
  | .hole => rfl
  | .left c r => by simp [fillPartCtxt, LabelCtxt.deg, fillPartCtxt_deg w c]
  | .right l c => by simp [fillPartCtxt, LabelCtxt.deg, fillPartCtxt_deg w c]

/-- `fillPartCtxt` turns `ctxtLabelSet` into `partSet`. -/
@[simp] theorem fillPartCtxt_partSet {d n : Nat} (w : Fin d → Fin n) :
    ∀ c : LabelCtxt (Fin d), (fillPartCtxt w c).partSet = ctxtLabelSet c
  | .hole => rfl
  | .left c r => by simp [fillPartCtxt, LabelCtxt.partSet, ctxtLabelSet, fillPartCtxt_partSet w c]
  | .right l c => by simp [fillPartCtxt, LabelCtxt.partSet, ctxtLabelSet, fillPartCtxt_partSet w c]

/-- `fillPartCtxt` preserves `CommCtxtRel`. -/
theorem fillPartCtxt_rel {d n : Nat} (w : Fin d → Fin n) {c₁ c₂ : LabelCtxt (Fin d)}
    (h : CommCtxtRel c₁ c₂) : CommCtxtRel (fillPartCtxt w c₁) (fillPartCtxt w c₂) := by
  induction h with
  | hole => exact .hole
  | ll _ hr ih => exact .ll ih (fillPartTree_rel w hr)
  | lr _ hr ih => exact .lr ih (fillPartTree_rel w hr)
  | rl hl _ ih => exact .rl (fillPartTree_rel w hl) ih
  | rr hl _ ih => exact .rr (fillPartTree_rel w hl) ih

/-- Strip variable labels from `LabelCtxt (Fin d × Fin n)`. -/
def stripVarCtxt {d n : Nat} : LabelCtxt (Fin d × Fin n) → LabelCtxt (Fin d)
  | .hole => .hole
  | .left c r => .left (stripVarCtxt c) (stripVarTree r)
  | .right l c => .right (stripVarTree l) (stripVarCtxt c)

/-- `stripVarCtxt` is a left inverse to `fillPartCtxt w`. -/
@[simp] theorem stripVarCtxt_fillPartCtxt {d n : Nat} (w : Fin d → Fin n) :
    ∀ c : LabelCtxt (Fin d), stripVarCtxt (fillPartCtxt w c) = c
  | .hole => rfl
  | .left c r => by simp [fillPartCtxt, stripVarCtxt, stripVarCtxt_fillPartCtxt w c]
  | .right l c => by simp [fillPartCtxt, stripVarCtxt, stripVarCtxt_fillPartCtxt w c]

/-- `stripVarCtxt` preserves `CommCtxtRel`. -/
theorem stripVarCtxt_rel {d n : Nat} {c₁ c₂ : LabelCtxt (Fin d × Fin n)} (h : CommCtxtRel c₁ c₂) :
    CommCtxtRel (stripVarCtxt c₁) (stripVarCtxt c₂) := by
  induction h with
  | hole => exact .hole
  | ll _ hr ih => exact .ll ih (stripVarTree_rel hr)
  | lr _ hr ih => exact .lr ih (stripVarTree_rel hr)
  | rl hl _ ih => exact .rl (stripVarTree_rel hl) ih
  | rr hl _ ih => exact .rr (stripVarTree_rel hl) ih

/-- `fillPartTree` depends only on coordinates in `treeLabelSet t`. -/
theorem fillPartTree_congr {d n : Nat} {w₁ w₂ : Fin d → Fin n} :
    ∀ {t : LabelTree (Fin d)}, (∀ i ∈ treeLabelSet t, w₁ i = w₂ i) → fillPartTree w₁ t = fillPartTree w₂ t
  | .leaf i, h => by simp [fillPartTree, h i (Finset.mem_singleton_self i)]
  | .node l r, h => congrArg₂ LabelTree.node
      (fillPartTree_congr fun i hi => h i (Finset.mem_union_left _ hi))
      (fillPartTree_congr fun i hi => h i (Finset.mem_union_right _ hi))

/-- `fillPartCtxt` depends only on coordinates in `ctxtLabelSet c`. -/
theorem fillPartCtxt_congr {d n : Nat} {w₁ w₂ : Fin d → Fin n} :
    ∀ {c : LabelCtxt (Fin d)}, (∀ i ∈ ctxtLabelSet c, w₁ i = w₂ i) → fillPartCtxt w₁ c = fillPartCtxt w₂ c
  | .hole, _ => rfl
  | .left _ _, h => congrArg₂ LabelCtxt.left
      (fillPartCtxt_congr fun i hi => h i (Finset.mem_union_left _ hi))
      (fillPartTree_congr fun i hi => h i (Finset.mem_union_right _ hi))
  | .right _ _, h => congrArg₂ LabelCtxt.right
      (fillPartTree_congr fun i hi => h i (Finset.mem_union_left _ hi))
      (fillPartCtxt_congr fun i hi => h i (Finset.mem_union_right _ hi))

/-- `fillPartCtxt` commutes with plugging `fillPartTree`. -/
theorem fillPartCtxt_plug {d n : Nat} (w : Fin d → Fin n) (c : LabelCtxt (Fin d))
    (t : LabelTree (Fin d)) : (fillPartCtxt w c).plug (fillPartTree w t) = fillPartTree w (c.plug t) := by
  induction c with
  | hole => rfl
  | left c r ih => simp [fillPartCtxt, LabelCtxt.plug, fillPartTree, ih]
  | right l c ih => simp [fillPartCtxt, LabelCtxt.plug, fillPartTree, ih]

/-- Lift `fillPartTree` to commutative trees `CommTree (Fin d) → CommTree (Fin d × Fin n)`. -/
def fillCommTree {d n : Nat} (w : Fin d → Fin n) : CommTree (Fin d) → CommTree (Fin d × Fin n) :=
  Quotient.lift (fun t => Quotient.mk (commTreeSetoid _) (fillPartTree w t))
    fun _ _ h => Quotient.sound (fillPartTree_rel w h)

/-- Lift `fillPartCtxt` to commutative contexts `CommCtxt (Fin d) → CommCtxt (Fin d × Fin n)`. -/
def fillCommCtxt {d n : Nat} (w : Fin d → Fin n) : CommCtxt (Fin d) → CommCtxt (Fin d × Fin n) :=
  Quotient.lift (fun c => Quotient.mk (commCtxtSetoid _) (fillPartCtxt w c))
    fun _ _ h => Quotient.sound (fillPartCtxt_rel w h)

/-- `fillCommTree w` is injective on `CommTree (Fin d)`. -/
theorem fillCommTree_inj {d n : Nat} (w : Fin d → Fin n) : Function.Injective (fillCommTree w) := by
  intro a b hab
  obtain ⟨t₁, rfl⟩ := Quotient.exists_rep a; obtain ⟨t₂, rfl⟩ := Quotient.exists_rep b
  have hrel : CommTreeRel (fillPartTree w t₁) (fillPartTree w t₂) := Quotient.exact hab
  have hs := stripVarTree_rel hrel
  rw [stripVarTree_fillPartTree, stripVarTree_fillPartTree] at hs
  exact Quotient.sound hs

/-- `fillCommCtxt w` is injective on `CommCtxt (Fin d)`. -/
theorem fillCommCtxt_inj {d n : Nat} (w : Fin d → Fin n) : Function.Injective (fillCommCtxt w) := by
  intro a b hab
  obtain ⟨c₁, rfl⟩ := Quotient.exists_rep a; obtain ⟨c₂, rfl⟩ := Quotient.exists_rep b
  have hrel : CommCtxtRel (fillPartCtxt w c₁) (fillPartCtxt w c₂) := Quotient.exact hab
  have hs := stripVarCtxt_rel hrel
  rw [stripVarCtxt_fillPartCtxt, stripVarCtxt_fillPartCtxt] at hs
  exact Quotient.sound hs

/-- Commutative set-multilinear parse tree `σ ∈ T_d` (FLOS '20 Section 3.6): an unordered binary
tree with `d` leaves bijectively labeled by `Fin d`. -/
abbrev CommSMShape (d : Nat) : Type :=
  { σ : CommTreeLe (Fin d) d // σ.1.deg = d ∧ commTreeLabelSet σ.1 = Finset.univ }

/-- Associative slice of a commutative non-associative polynomial `f` on shape `σ : CommSMShape d`. -/
def commShapeWordPoly {F : Type*} {d n : Nat}
    (σ : CommSMShape d) (f : CommTree (Fin d × Fin n) → F) : (Fin d → Fin n) → F :=
  fun w => f (fillCommTree w σ.1.1)

/-- Set-multilinear commutative associative projection `smAssocProj d f` summing `f` over all
commutative parse trees `σ : CommSMShape d`. -/
noncomputable def smAssocProj {F : Type*} [CommSemiring F] {d n : Nat}
    (f : CommTree (Fin d × Fin n) → F) : (Fin d → Fin n) → F :=
  fun w => ∑ σ : CommSMShape d, commShapeWordPoly σ f w

/-- Commutative parse-tree support `commParseTrees d f` of `f : CommTree (Fin d × Fin n) → F`. -/
noncomputable def commParseTrees {F : Type*} [Zero F] {d n : Nat}
    (f : CommTree (Fin d × Fin n) → F) : Finset (CommSMShape d) := by
  classical
  exact Finset.univ.filter fun σ => ∃ w : Fin d → Fin n, commShapeWordPoly σ f w ≠ 0

/-- `smAssocProj f w` equals the sum over `commParseTrees f`. -/
theorem smAssocProj_eq_sum_commParseTrees {F : Type*} [CommSemiring F] {d n : Nat}
    (f : CommTree (Fin d × Fin n) → F) (w : Fin d → Fin n) :
    smAssocProj f w = ∑ σ ∈ commParseTrees f, commShapeWordPoly σ f w := by
  classical
  unfold smAssocProj commParseTrees; symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun σ _ hns => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_not] at hns
  exact hns w

/-- `commSubLabelSets σ.1.1` is nonempty (it contains `Finset.univ`). -/
theorem commSMShape_subLabelSets_nonempty {d : Nat} (σ : CommSMShape d) :
    (commSubLabelSets σ.1.1).Nonempty := by
  obtain ⟨t, ht⟩ := Quotient.exists_rep σ.1.1
  refine ⟨treeLabelSet t, ?_⟩
  rw [← ht]; exact mem_treeSubLabelSets_iff.mpr ⟨.hole, t, rfl, rfl⟩

/-- Minimum `setDist` between `A : Finset (Fin d)` and any subset spanned by `σ : CommSMShape d`. -/
def commShapeDist {d : Nat} (A : Finset (Fin d)) (σ : CommSMShape d) : Nat :=
  (commSubLabelSets σ.1.1).inf' (commSMShape_subLabelSets_nonempty σ) fun B => setDist A B

/-- `commShapeDist A σ ≤ δ` iff some `B ∈ commSubLabelSets σ.1.1` has `setDist A B ≤ δ`. -/
theorem commShapeDist_le_iff {d : Nat} (A : Finset (Fin d)) (σ : CommSMShape d) (δ : Nat) :
    commShapeDist A σ ≤ δ ↔ ∃ B ∈ commSubLabelSets σ.1.1, setDist A B ≤ δ :=
  Finset.inf'_le_iff (commSMShape_subLabelSets_nonempty σ)

/-- Part-injectivity helper for subtrees of a `CommSMShape d`. -/
private theorem part_injective_of_plug {d : Nat} {c : LabelCtxt (Fin d)} {t : LabelTree (Fin d)}
    (hdeg : (c.plug t).deg = d) (hlab : treeLabelSet (c.plug t) = Finset.univ) :
    t.deg = (treeLabelSet t).card ∧ ctxtLabelSet c = (treeLabelSet t)ᶜ ∧
      c.deg = (ctxtLabelSet c).card + 1 := by
  have hle_t : ∀ s : LabelTree (Fin d), (treeLabelSet s).card ≤ s.deg := fun s => by
    induction s with
    | leaf _ => simp [treeLabelSet, LabelTree.deg]
    | node _ _ ihl ihr => exact (Finset.card_union_le _ _).trans (Nat.add_le_add ihl ihr)
  have hle_c : ∀ c' : LabelCtxt (Fin d), (ctxtLabelSet c').card + 1 ≤ c'.deg := fun c' => by
    induction c' with
    | hole => simp [ctxtLabelSet, LabelCtxt.deg]
    | left c' r ih =>
        simp only [ctxtLabelSet, LabelCtxt.deg]
        have := Finset.card_union_le (ctxtLabelSet c') (treeLabelSet r); have := hle_t r; omega
    | right l c' ih =>
        simp only [ctxtLabelSet, LabelCtxt.deg]
        have := Finset.card_union_le (treeLabelSet l) (ctxtLabelSet c'); have := hle_t l; omega
  have hpd := c.plug_deg t
  have hunion : ctxtLabelSet c ∪ treeLabelSet t = Finset.univ := by rw [← plug_treeLabelSet, hlab]
  have hucard : (ctxtLabelSet c ∪ treeLabelSet t).card = d := by rw [hunion, Finset.card_univ, Fintype.card_fin]
  have := hle_t t; have := hle_c c
  have := Finset.card_union_add_card_inter (ctxtLabelSet c) (treeLabelSet t)
  have hdisj : Disjoint (ctxtLabelSet c) (treeLabelSet t) := by
    rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]; omega
  have hcompl : ctxtLabelSet c = (treeLabelSet t)ᶜ := by
    ext x; simp only [Finset.mem_compl]
    exact ⟨fun hc ht => Finset.disjoint_left.mp hdisj hc ht,
      fun hnt => (Finset.mem_union.mp (hunion ▸ Finset.mem_univ x)).resolve_right hnt⟩
  exact ⟨by omega, hcompl, by omega⟩

/-- Single commutative-shape rank bound: for any `σ : CommSMShape d` and `B ∈ commSubLabelSets σ.1.1`,
`(partDerivMat (commShapeWordPoly σ f) B).rank ≤ (commHankelBlock B f).rank`. -/
theorem partDerivMat_commShapeWordPoly_rank_le {F : Type*} [Field F] {d n : Nat}
    (f : CommTree (Fin d × Fin n) → F) (σ : CommSMShape d) (B : Finset (Fin d))
    (hB : B ∈ commSubLabelSets σ.1.1) :
    (partDerivMat (commShapeWordPoly σ f) B).rank ≤ (commHankelBlock B f).rank := by
  by_cases hn0 : n = 0
  · subst hn0
    obtain ⟨t, ht⟩ := Quotient.exists_rep σ.1.1
    have hBne : B.Nonempty := by rw [← ht] at hB; exact treeSubLabelSets_nonempty_mem hB
    obtain ⟨i, hi⟩ := hBne
    have _ : IsEmpty ({ j : Fin d // j ∈ B } → Fin 0) := ⟨fun v => Fin.elim0 (v ⟨i, hi⟩)⟩
    have hle := Matrix.rank_le_card_width (partDerivMat (commShapeWordPoly σ f) B)
    rw [Fintype.card_eq_zero] at hle; exact Nat.le_trans hle (Nat.zero_le _)
  let d0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn0⟩
  obtain ⟨t₀, ht₀⟩ := Quotient.exists_rep σ.1.1
  have hB' : B ∈ treeSubLabelSets t₀ := by rw [← ht₀] at hB; exact hB
  obtain ⟨c, t, hplug, htl⟩ := mem_treeSubLabelSets_iff.mp hB'
  have ht0_deg : t₀.deg = d := by have := σ.2.1; rwa [← ht₀] at this
  have ht0_lab : treeLabelSet t₀ = Finset.univ := by have := σ.2.2; rwa [← ht₀] at this
  obtain ⟨htdeg, hclab, hcdeg⟩ := part_injective_of_plug ((congrArg LabelTree.deg hplug).trans ht0_deg)
    ((congrArg treeLabelSet hplug).trans ht0_lab)
  rw [htl] at htdeg hclab
  have hcle : c.deg ≤ d := by
    have hpd := c.plug_deg t; have ht1 := t.one_le_deg; rw [hplug, ht0_deg] at hpd; omega
  have htle : t.deg ≤ d := by
    have hpd := c.plug_deg t; have hc1 := c.one_le_deg; rw [hplug, ht0_deg] at hpd; omega
  let extU (u : { i : Fin d // i ∉ B } → Fin n) : Fin d → Fin n :=
    fun i => if hi : i ∈ B then d0 else u ⟨i, hi⟩
  let extV (v : { i : Fin d // i ∈ B } → Fin n) : Fin d → Fin n :=
    fun i => if hi : i ∈ B then v ⟨i, hi⟩ else d0
  let rowMap : ({ i : Fin d // i ∉ B } → Fin n) →
      { γ : CommCtxtLe (Fin d × Fin n) d // γ.1.partSet = Bᶜ ∧ γ.1.deg = Bᶜ.card + 1 } := fun u =>
    ⟨⟨Quotient.mk (commCtxtSetoid _) (fillPartCtxt (extU u) c), by
        change (fillPartCtxt (extU u) c).deg ≤ d; simpa using hcle⟩,
      by simp [CommCtxt.partSet, hclab], by simp [CommCtxt.deg, hcdeg, hclab]⟩
  let colMap : ({ i : Fin d // i ∈ B } → Fin n) →
      { u : CommTreeLe (Fin d × Fin n) d // u.1.partSet = B ∧ u.1.deg = B.card } := fun v =>
    ⟨⟨Quotient.mk (commTreeSetoid _) (fillPartTree (extV v) t), by
        change (fillPartTree (extV v) t).deg ≤ d; simpa using htle⟩,
      by simp [CommTree.partSet, htl], by simp [CommTree.deg, htdeg]⟩
  have hsub : partDerivMat (commShapeWordPoly σ f) B = (commHankelBlock B f).submatrix rowMap colMap := by
    ext u v
    simp only [partDerivMat, Matrix.submatrix_apply, commHankelBlock, Matrix.of_apply,
      commShapeWordPoly, rowMap, colMap]
    congr 1; rw [← ht₀]
    change fillCommTree (interleave B u v) (Quotient.mk (commTreeSetoid _) t₀) =
      Quotient.mk (commTreeSetoid _) ((fillPartCtxt (extU u) c).plug (fillPartTree (extV v) t))
    dsimp only [fillCommTree]; apply congrArg (Quotient.mk (commTreeSetoid _))
    rw [← hplug, ← fillPartCtxt_plug]
    congr 1
    · exact fillPartCtxt_congr fun i hi => by
        have hnot : i ∉ B := by rw [hclab] at hi; simpa using hi
        simp [interleave, extU, hnot]
    · exact fillPartTree_congr fun i hi => by
        rw [htl] at hi; simp [interleave, extV, hi]
  rw [hsub]; exact matrix_rank_submatrix_le _ _ _

/-- **FLOS '20 Theorem 15 (`flos20_thm15_comm_parse_tree_rank_le`):**
Over every field `F`, for ANY circuit `C : NonAssocCircuit F (Fin d × Fin n)` (even with squaring
gates `v₁ × v₁`), if every commutative parse tree `σ ∈ commParseTrees C.evalCommOut` spans a subset
at distance at most `δ` from `A`, then
`(partDerivMat (smAssocProj C.evalCommOut) A).rank ≤ (commParseTrees C.evalCommOut).card * n ^ δ * C.size`. -/
theorem flos20_thm15_comm_parse_tree_rank_le {F : Type*} [Field F] {d n : Nat}
    (C : NonAssocCircuit F (Fin d × Fin n)) (A : Finset (Fin d)) (δ : Nat)
    (hdist : ∀ σ ∈ commParseTrees C.evalCommOut, commShapeDist A σ ≤ δ) :
    (partDerivMat (smAssocProj C.evalCommOut) A).rank ≤
      (commParseTrees C.evalCommOut).card * n ^ δ * C.size := by
  by_cases hn0 : n = 0
  · subst hn0
    by_cases hA : A.Nonempty
    · obtain ⟨i, hi⟩ := hA
      have _ : IsEmpty ({ j : Fin d // j ∈ A } → Fin 0) := ⟨fun v => Fin.elim0 (v ⟨i, hi⟩)⟩
      have hle := Matrix.rank_le_card_width (partDerivMat (smAssocProj C.evalCommOut) A)
      rw [Fintype.card_eq_zero] at hle; exact Nat.le_trans hle (Nat.zero_le _)
    · by_cases hd0 : d = 0
      · subst hd0
        have hzero : partDerivMat (smAssocProj C.evalCommOut) A = 0 := by
          ext u v; simp only [partDerivMat, Matrix.of_apply, smAssocProj, Matrix.zero_apply]
          refine Finset.sum_eq_zero fun σ _ => ?_
          obtain ⟨t, ht⟩ := Quotient.exists_rep σ.1.1
          have ht1 := t.one_le_deg; have h0 := σ.2.1; rw [← ht] at h0; change t.deg = 0 at h0; omega
        rw [hzero, Matrix.rank_zero]; exact Nat.zero_le _
      · have hAc : Aᶜ.Nonempty := ⟨⟨0, Nat.pos_of_ne_zero hd0⟩, by
          simp only [Finset.mem_compl]; intro hm; exact hA ⟨_, hm⟩⟩
        obtain ⟨i, hi⟩ := hAc
        have _ : IsEmpty ({ j : Fin d // j ∉ A } → Fin 0) :=
          ⟨fun u => Fin.elim0 (u ⟨i, by simpa using hi⟩)⟩
        have hle := Matrix.rank_le_card_height (partDerivMat (smAssocProj C.evalCommOut) A)
        rw [Fintype.card_eq_zero] at hle; exact Nat.le_trans hle (Nat.zero_le _)
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  have hsum : partDerivMat (smAssocProj C.evalCommOut) A =
      ∑ σ ∈ commParseTrees C.evalCommOut, partDerivMat (commShapeWordPoly σ C.evalCommOut) A := by
    ext u v; rw [Matrix.sum_apply]; exact smAssocProj_eq_sum_commParseTrees C.evalCommOut _
  rw [hsum]
  calc (∑ σ ∈ commParseTrees C.evalCommOut, partDerivMat (commShapeWordPoly σ C.evalCommOut) A).rank
      ≤ ∑ σ ∈ commParseTrees C.evalCommOut, (partDerivMat (commShapeWordPoly σ C.evalCommOut) A).rank :=
        matrix_rank_finset_sum_le _ _
    _ ≤ ∑ _σ ∈ commParseTrees C.evalCommOut, n ^ δ * C.size := by
        refine Finset.sum_le_sum fun σ hσ => ?_
        obtain ⟨B, hB, hle⟩ := (commShapeDist_le_iff A σ δ).mp (hdist σ hσ)
        calc (partDerivMat (commShapeWordPoly σ C.evalCommOut) A).rank
            ≤ (Fintype.card (Fin n)) ^ setDist A B *
                (partDerivMat (commShapeWordPoly σ C.evalCommOut) B).rank :=
              flos20_lemma9_partDeriv_dist_le _ A B
          _ ≤ n ^ δ * (commHankelBlock B C.evalCommOut).rank := by
              rw [Fintype.card_fin]
              exact Nat.mul_le_mul (Nat.pow_le_pow_right hn_pos hle)
                (partDerivMat_commShapeWordPoly_rank_le C.evalCommOut σ B hB)
          _ ≤ n ^ δ * C.size := Nat.mul_le_mul_left _ (flos20_comm_hankelBlock_lb C B)
    _ = (commParseTrees C.evalCommOut).card * n ^ δ * C.size := by
        rw [Finset.sum_const, smul_eq_mul, Nat.mul_assoc]

/-- Unique minimum-key subset spanned by `σ : CommSMShape d` for an injective `key : Finset (Fin d) → Nat`. -/
noncomputable def minKeySubset {d : Nat} (key : Finset (Fin d) → Nat) (σ : CommSMShape d) :
    Finset (Fin d) :=
  Classical.choose (Finset.exists_min_image (commSubLabelSets σ.1.1) key (commSMShape_subLabelSets_nonempty σ))

/-- Specification of `minKeySubset`. -/
theorem minKeySubset_spec {d : Nat} (key : Finset (Fin d) → Nat) (σ : CommSMShape d) :
    minKeySubset key σ ∈ commSubLabelSets σ.1.1 ∧
    ∀ S ∈ commSubLabelSets σ.1.1, key (minKeySubset key σ) ≤ key S :=
  Classical.choose_spec (Finset.exists_min_image (commSubLabelSets σ.1.1) key (commSMShape_subLabelSets_nonempty σ))

/-- Partial commutative sum `f_B` over all `σ : CommSMShape d` whose minimum-key subset is `B`. -/
noncomputable def subsetGroupPoly {F : Type*} [CommSemiring F] {d n : Nat}
    (key : Finset (Fin d) → Nat) (f : CommTree (Fin d × Fin n) → F) (B : Finset (Fin d)) :
    (Fin d → Fin n) → F :=
  fun w => ∑ σ ∈ Finset.univ.filter (fun σ : CommSMShape d => minKeySubset key σ = B),
    commShapeWordPoly σ f w

-- Helper: lift a `CommCtxtLe (Fin d) d` matching `Bᶜ` into a row index of `commHankelBlock B f`.
private noncomputable def lemma29fR {d n : Nat} (B : Finset (Fin d)) (w : Fin d → Fin n)
    (γ : CommCtxtLe (Fin d) d) (hlab : commCtxtLabelSet γ.1 = Bᶜ) (hdeg : γ.1.deg = Bᶜ.card + 1) :
    { γ' : CommCtxtLe (Fin d × Fin n) d // γ'.1.partSet = Bᶜ ∧ γ'.1.deg = Bᶜ.card + 1 } :=
  ⟨⟨fillCommCtxt w γ.1, by
      have hγ2 := γ.2; obtain ⟨c, hc⟩ := Quotient.exists_rep γ.1; rw [← hc] at hγ2 ⊢
      change (fillPartCtxt w c).deg ≤ d; change c.deg ≤ d at hγ2; simpa using hγ2⟩,
    by dsimp only; obtain ⟨c, hc⟩ := Quotient.exists_rep γ.1; rw [← hc] at hlab ⊢
       change (fillPartCtxt w c).partSet = Bᶜ; change ctxtLabelSet c = Bᶜ at hlab; simpa using hlab,
    by dsimp only; obtain ⟨c, hc⟩ := Quotient.exists_rep γ.1; rw [← hc] at hdeg ⊢
       change (fillPartCtxt w c).deg = Bᶜ.card + 1; change c.deg = Bᶜ.card + 1 at hdeg; simpa using hdeg⟩

-- Helper: lift a `CommTreeLe (Fin d) d` matching `B` into a column index of `commHankelBlock B f`.
private noncomputable def lemma29fC {d n : Nat} (B : Finset (Fin d)) (w : Fin d → Fin n)
    (τ : CommTreeLe (Fin d) d) (hlab : commTreeLabelSet τ.1 = B) (hdeg : τ.1.deg = B.card) :
    { u' : CommTreeLe (Fin d × Fin n) d // u'.1.partSet = B ∧ u'.1.deg = B.card } :=
  ⟨⟨fillCommTree w τ.1, by
      have hτ2 := τ.2; obtain ⟨t, ht⟩ := Quotient.exists_rep τ.1; rw [← ht] at hτ2 ⊢
      change (fillPartTree w t).deg ≤ d; change t.deg ≤ d at hτ2; simpa using hτ2⟩,
    by dsimp only; obtain ⟨t, ht⟩ := Quotient.exists_rep τ.1; rw [← ht] at hlab ⊢
       change (fillPartTree w t).partSet = B; change treeLabelSet t = B at hlab; simpa using hlab,
    by dsimp only; obtain ⟨t, ht⟩ := Quotient.exists_rep τ.1; rw [← ht] at hdeg ⊢
       change (fillPartTree w t).deg = B.card; change t.deg = B.card at hdeg; simpa using hdeg⟩

/-- Helper: plugging `lemma29fR` and `lemma29fC` reproduces `fillCommTree (interleave B u v)`. -/
private theorem lemma29_plug_eq {d n : Nat} (B : Finset (Fin d)) (d0 : Fin n)
    (u : { i : Fin d // i ∉ B } → Fin n) (v : { i : Fin d // i ∈ B } → Fin n)
    (γ : CommCtxtLe (Fin d) d) (hγlab : commCtxtLabelSet γ.1 = Bᶜ) (hγdeg : γ.1.deg = Bᶜ.card + 1)
    (τ : CommTreeLe (Fin d) d) (hτlab : commTreeLabelSet τ.1 = B) (hτdeg : τ.1.deg = B.card) :
    (lemma29fR B (fun i => if hi : i ∈ B then d0 else u ⟨i, hi⟩) γ hγlab hγdeg).1.1.plug
      (lemma29fC B (fun i => if hi : i ∈ B then v ⟨i, hi⟩ else d0) τ hτlab hτdeg).1.1 =
      fillCommTree (interleave B u v) (γ.1.plug τ.1) := by
  obtain ⟨c, hc⟩ := Quotient.exists_rep γ.1
  obtain ⟨t, ht⟩ := Quotient.exists_rep τ.1
  rw [← hc] at hγlab; rw [← ht] at hτlab
  dsimp only [lemma29fR, lemma29fC]
  rw [← hc, ← ht]
  change Quotient.mk (commTreeSetoid _)
      ((fillPartCtxt (fun i => if hi : i ∈ B then d0 else u ⟨i, hi⟩) c).plug
        (fillPartTree (fun i => if hi : i ∈ B then v ⟨i, hi⟩ else d0) t)) =
    Quotient.mk (commTreeSetoid _) (fillPartTree (interleave B u v) (c.plug t))
  apply congrArg (Quotient.mk (commTreeSetoid _)); rw [← fillPartCtxt_plug]
  congr 1
  · exact fillPartCtxt_congr fun i hi => by
      change ctxtLabelSet c = Bᶜ at hγlab
      have hnot : i ∉ B := by rw [hγlab] at hi; exact Finset.mem_compl.mp hi
      simp [interleave, hnot]
  · exact fillPartTree_congr fun i hi => by
      change treeLabelSet t = B at hτlab
      rw [hτlab] at hi; simp [interleave, hi]

/-- **FLOS '20 Lemma 29 (`flos20_lemma29_comm_subset_hankel_rank_le`):**
Over every field `F`, for any injective ordering `key : Finset (Fin d) → Nat` and any subset
`B : Finset (Fin d)`, the grouped partial-derivative matrix `partDerivMat (subsetGroupPoly key f B) B`
factors as `L * commHankelBlock B f * R`, so its rank is at most `(commHankelBlock B f).rank`. -/
theorem flos20_lemma29_comm_subset_hankel_rank_le {F : Type*} [Field F] {d n : Nat}
    (key : Finset (Fin d) → Nat) (hkey : Function.Injective key)
    (f : CommTree (Fin d × Fin n) → F) (B : Finset (Fin d)) :
    (partDerivMat (subsetGroupPoly key f B) B).rank ≤ (commHankelBlock B f).rank := by
  classical
  by_cases hBne : B.Nonempty
  · by_cases hn0 : n = 0
    · subst hn0
      obtain ⟨i, hi⟩ := hBne
      have _ : IsEmpty ({ j : Fin d // j ∈ B } → Fin 0) := ⟨fun v => Fin.elim0 (v ⟨i, hi⟩)⟩
      have hle := Matrix.rank_le_card_width (partDerivMat (subsetGroupPoly key f B) B)
      rw [Fintype.card_eq_zero] at hle; exact Nat.le_trans hle (Nat.zero_le _)
    let d0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn0⟩
    let extU (u : { i : Fin d // i ∉ B } → Fin n) : Fin d → Fin n :=
      fun i => if hi : i ∈ B then d0 else u ⟨i, hi⟩
    let extV (v : { i : Fin d // i ∈ B } → Fin n) : Fin d → Fin n :=
      fun i => if hi : i ∈ B then v ⟨i, hi⟩ else d0
    let CB : Finset (CommCtxtLe (Fin d) d) := Finset.univ.filter fun γ =>
      commCtxtLabelSet γ.1 = Bᶜ ∧ γ.1.deg = Bᶜ.card + 1 ∧
      ∀ S ∈ commCtxtSubLabelSets γ.1 B, key B ≤ key S
    let TB : Finset (CommTreeLe (Fin d) d) := Finset.univ.filter fun τ =>
      commTreeLabelSet τ.1 = B ∧ τ.1.deg = B.card ∧
      ∀ S ∈ commSubLabelSets τ.1, key B ≤ key S
    let RowBlk := { γ : CommCtxtLe (Fin d × Fin n) d // γ.1.partSet = Bᶜ ∧ γ.1.deg = Bᶜ.card + 1 }
    let ColBlk := { u : CommTreeLe (Fin d × Fin n) d // u.1.partSet = B ∧ u.1.deg = B.card }
    let fR (u : { i : Fin d // i ∉ B } → Fin n) (γ : { γ : CommCtxtLe (Fin d) d // γ ∈ CB }) : RowBlk :=
      lemma29fR B (extU u) γ.1 (Finset.mem_filter.mp γ.2).2.1 (Finset.mem_filter.mp γ.2).2.2.1
    let fC (v : { i : Fin d // i ∈ B } → Fin n) (τ : { τ : CommTreeLe (Fin d) d // τ ∈ TB }) : ColBlk :=
      lemma29fC B (extV v) τ.1 (Finset.mem_filter.mp τ.2).2.1 (Finset.mem_filter.mp τ.2).2.2.1
    let L : Matrix ({ i : Fin d // i ∉ B } → Fin n) RowBlk F :=
      Matrix.of fun u r => if r ∈ CB.attach.image (fR u) then 1 else 0
    let R : Matrix ColBlk ({ i : Fin d // i ∈ B } → Fin n) F :=
      Matrix.of fun c v => if c ∈ TB.attach.image (fC v) then 1 else 0
    have hfR_inj : ∀ u, Function.Injective (fR u) := fun u a b h =>
      Subtype.ext (Subtype.ext (fillCommCtxt_inj (extU u) (congrArg (fun x : RowBlk => x.1.1) h)))
    have hfC_inj : ∀ v, Function.Injective (fC v) := fun v a b h =>
      Subtype.ext (Subtype.ext (fillCommTree_inj (extV v) (congrArg (fun x : ColBlk => x.1.1) h)))
    have hplug_sm : ∀ (γ : { γ : CommCtxtLe (Fin d) d // γ ∈ CB })
        (τ : { τ : CommTreeLe (Fin d) d // τ ∈ TB }),
        (γ.1.1.plug τ.1.1).deg = d ∧ commTreeLabelSet (γ.1.1.plug τ.1.1) = Finset.univ := by
      intro γ τ
      have hγ := (Finset.mem_filter.mp γ.2).2; have hτ := (Finset.mem_filter.mp τ.2).2
      obtain ⟨c, hc⟩ := Quotient.exists_rep γ.1.1; obtain ⟨t, ht⟩ := Quotient.exists_rep τ.1.1
      rw [← hc] at hγ; rw [← ht] at hτ; rw [← hc, ← ht]
      change (c.plug t).deg = d ∧ treeLabelSet (c.plug t) = Finset.univ
      have hpd := c.plug_deg t; have hpl := plug_treeLabelSet c t
      have hc1 : c.deg = Bᶜ.card + 1 := hγ.2.1; have ht1 : t.deg = B.card := hτ.2.1
      have hsum : Bᶜ.card + B.card = d := by
        rw [Finset.card_compl, Fintype.card_fin]
        have := Finset.card_le_univ B; rw [Fintype.card_fin] at this; omega
      have hcl : ctxtLabelSet c = Bᶜ := hγ.1
      have htl : treeLabelSet t = B := hτ.1
      exact ⟨by omega, by rw [hpl, hcl, htl]; ext x; simp; tauto⟩
    have hfac : partDerivMat (subsetGroupPoly key f B) B = L * commHankelBlock B f * R := by
      ext u v
      simp only [partDerivMat, Matrix.of_apply, subsetGroupPoly, Matrix.mul_apply, commHankelBlock]
      have hLsum : ∀ c : ColBlk,
          (∑ r : RowBlk, L u r * f (r.1.1.plug c.1.1)) =
            ∑ γ ∈ CB.attach, f ((fR u γ).1.1.plug c.1.1) := by
        intro c
        calc (∑ r : RowBlk, L u r * f (r.1.1.plug c.1.1))
            = ∑ r ∈ CB.attach.image (fR u), f (r.1.1.plug c.1.1) := by
              rw [← Finset.univ_inter (CB.attach.image (fR u)), ← Finset.filter_mem_eq_inter,
                Finset.sum_filter]
              congr 1; funext r; dsimp only [L, Matrix.of_apply]; split_ifs <;> simp
          _ = ∑ γ ∈ CB.attach, f ((fR u γ).1.1.plug c.1.1) :=
              Finset.sum_image fun a _ b _ h => hfR_inj u h
      have hRsum : (∑ c : ColBlk, (∑ r : RowBlk, L u r * f (r.1.1.plug c.1.1)) * R c v) =
          ∑ p ∈ CB.attach ×ˢ TB.attach, f ((fR u p.1).1.1.plug (fC v p.2).1.1) := by
        calc (∑ c : ColBlk, (∑ r : RowBlk, L u r * f (r.1.1.plug c.1.1)) * R c v)
            = ∑ c ∈ TB.attach.image (fC v), ∑ r : RowBlk, L u r * f (r.1.1.plug c.1.1) := by
              rw [← Finset.univ_inter (TB.attach.image (fC v)), ← Finset.filter_mem_eq_inter,
                Finset.sum_filter]
              congr 1; funext c; dsimp only [R, Matrix.of_apply]; split_ifs <;> simp
          _ = ∑ τ ∈ TB.attach, ∑ r : RowBlk, L u r * f (r.1.1.plug (fC v τ).1.1) :=
              Finset.sum_image fun a _ b _ h => hfC_inj v h
          _ = ∑ τ ∈ TB.attach, ∑ γ ∈ CB.attach, f ((fR u γ).1.1.plug (fC v τ).1.1) :=
              Finset.sum_congr rfl fun τ _ => hLsum (fC v τ)
          _ = ∑ γ ∈ CB.attach, ∑ τ ∈ TB.attach, f ((fR u γ).1.1.plug (fC v τ).1.1) := Finset.sum_comm
          _ = ∑ p ∈ CB.attach ×ˢ TB.attach, f ((fR u p.1).1.1.plug (fC v p.2).1.1) :=
              (Finset.sum_product' CB.attach TB.attach fun γ τ => f ((fR u γ).1.1.plug (fC v τ).1.1)).symm
      rw [hRsum]; symm
      let Φ : { γ : CommCtxtLe (Fin d) d // γ ∈ CB } × { τ : CommTreeLe (Fin d) d // τ ∈ TB } →
          CommSMShape d := fun p =>
        ⟨⟨p.1.1.1.plug p.2.1.1, (hplug_sm p.1 p.2).1.le⟩, hplug_sm p.1 p.2⟩
      refine Finset.sum_nbij Φ ?_ ?_ ?_ ?_
      · intro p _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hγ := (Finset.mem_filter.mp p.1.2).2; have hτ := (Finset.mem_filter.mp p.2.2).2
        obtain ⟨c, hc⟩ := Quotient.exists_rep p.1.1.1; obtain ⟨t, ht⟩ := Quotient.exists_rep p.2.1.1
        have hsub_eq : commSubLabelSets (Φ p).1.1 =
            commCtxtSubLabelSets p.1.1.1 B ∪ commSubLabelSets p.2.1.1 := by
          change commSubLabelSets (p.1.1.1.plug p.2.1.1) = _
          rw [← hc, ← ht]; have htl : treeLabelSet t = B := by rw [← ht] at hτ; exact hτ.1
          change treeSubLabelSets (c.plug t) = ctxtSubLabelSets c B ∪ treeSubLabelSets t
          rw [← htl]; exact treeSubLabelSets_plug c t
        have hB_in : B ∈ commSubLabelSets (Φ p).1.1 := by
          rw [hsub_eq]; apply Finset.mem_union_right
          rw [← ht] at hτ ⊢; have htl : treeLabelSet t = B := hτ.1
          exact mem_treeSubLabelSets_iff.mpr ⟨.hole, t, rfl, htl⟩
        have hspec := minKeySubset_spec key (Φ p)
        have hle1 : key (minKeySubset key (Φ p)) ≤ key B := hspec.2 B hB_in
        have hle2 : key B ≤ key (minKeySubset key (Φ p)) := by
          have hm := hspec.1; rw [hsub_eq, Finset.mem_union] at hm
          exact hm.elim (hγ.2.2 _) (hτ.2.2 _)
        exact hkey (le_antisymm hle1 hle2)
      · intro p₁ _ p₂ _ hEq
        have hplug : p₁.1.1.1.plug p₁.2.1.1 = p₂.1.1.1.plug p₂.2.1.1 :=
          congrArg (fun x : CommSMShape d => x.1.1) hEq
        obtain ⟨c₁, hc₁⟩ := Quotient.exists_rep p₁.1.1.1; obtain ⟨t₁, ht₁⟩ := Quotient.exists_rep p₁.2.1.1
        obtain ⟨c₂, hc₂⟩ := Quotient.exists_rep p₂.1.1.1; obtain ⟨t₂, ht₂⟩ := Quotient.exists_rep p₂.2.1.1
        have hγ1 := (Finset.mem_filter.mp p₁.1.2).2; have hτ1 := (Finset.mem_filter.mp p₁.2.2).2
        have hγ2 := (Finset.mem_filter.mp p₂.1.2).2; have hτ2 := (Finset.mem_filter.mp p₂.2.2).2
        rw [← hc₁, ← ht₁, ← hc₂, ← ht₂] at hplug
        rw [← hc₁] at hγ1; rw [← ht₁] at hτ1; rw [← hc₂] at hγ2; rw [← ht₂] at hτ2
        have hc1l : ctxtLabelSet c₁ = Bᶜ := hγ1.1
        have hc2l : ctxtLabelSet c₂ = Bᶜ := hγ2.1
        have ⟨hc, ht⟩ := comm_plug_unique_of_labelSet hBne (Quotient.exact hplug) hτ1.1 hτ2.1
          (by rw [hc1l]; exact disjoint_compl_left) (by rw [hc2l]; exact disjoint_compl_left)
        exact Prod.ext (Subtype.ext (Subtype.ext (by rw [← hc₁, ← hc₂]; exact Quotient.sound hc)))
          (Subtype.ext (Subtype.ext (by rw [← ht₁, ← ht₂]; exact Quotient.sound ht)))
      · intro σ hσ
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        have hspec := minKeySubset_spec key σ; rw [hσ] at hspec
        obtain ⟨t₀, ht₀⟩ := Quotient.exists_rep σ.1.1
        have hBin : B ∈ treeSubLabelSets t₀ := by rw [← ht₀] at hspec; exact hspec.1
        obtain ⟨c, t, hplug, htl⟩ := mem_treeSubLabelSets_iff.mp hBin
        have ht0_deg : t₀.deg = d := by have := σ.2.1; rwa [← ht₀] at this
        have ht0_lab : treeLabelSet t₀ = Finset.univ := by have := σ.2.2; rwa [← ht₀] at this
        obtain ⟨htdeg, hclab, hcdeg⟩ := part_injective_of_plug ((congrArg LabelTree.deg hplug).trans ht0_deg)
          ((congrArg treeLabelSet hplug).trans ht0_lab)
        rw [htl] at htdeg hclab
        have hcle : c.deg ≤ d := by
          have hpd := c.plug_deg t; have ht1 := t.one_le_deg; rw [hplug, ht0_deg] at hpd; omega
        have htle : t.deg ≤ d := by
          have hpd := c.plug_deg t; have hc1 := c.one_le_deg; rw [hplug, ht0_deg] at hpd; omega
        have hsub_eq : commSubLabelSets σ.1.1 = ctxtSubLabelSets c B ∪ treeSubLabelSets t := by
          rw [← ht₀, ← hplug]; change treeSubLabelSets (c.plug t) = _
          rw [← htl]; exact treeSubLabelSets_plug c t
        let γ : CommCtxtLe (Fin d) d := ⟨Quotient.mk (commCtxtSetoid _) c, hcle⟩
        let τ : CommTreeLe (Fin d) d := ⟨Quotient.mk (commTreeSetoid _) t, htle⟩
        have hγCB : γ ∈ CB := by
          simp only [CB, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨hclab, by rw [← hclab]; exact hcdeg, fun S hS => hspec.2 S ?_⟩
          rw [hsub_eq]; exact Finset.mem_union_left _ hS
        have hτTB : τ ∈ TB := by
          simp only [TB, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨htl, htdeg, fun S hS => hspec.2 S ?_⟩
          rw [hsub_eq]; exact Finset.mem_union_right _ hS
        exact ⟨(⟨γ, hγCB⟩, ⟨τ, hτTB⟩), Finset.mem_coe.mpr (Finset.mem_product.mpr
          ⟨Finset.mem_attach _ _, Finset.mem_attach _ _⟩),
          Subtype.ext (Subtype.ext (by change Quotient.mk (commTreeSetoid _) (c.plug t) = σ.1.1; rw [hplug, ht₀]))⟩
      · intro p _
        exact congrArg f (lemma29_plug_eq B d0 u v p.1.1
          (Finset.mem_filter.mp p.1.2).2.1 (Finset.mem_filter.mp p.1.2).2.2.1
          p.2.1 (Finset.mem_filter.mp p.2.2).2.1 (Finset.mem_filter.mp p.2.2).2.2.1)
    rw [hfac]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · -- `B = ∅`: no `σ : CommSMShape d` can have `minKeySubset key σ = ∅` since every spanned subset is nonempty
    have hzero : partDerivMat (subsetGroupPoly key f B) B = 0 := by
      ext u v; simp only [partDerivMat, Matrix.of_apply, subsetGroupPoly, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun σ hσ => ?_
      exfalso; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      have hmem := (minKeySubset_spec key σ).1; rw [hσ] at hmem
      obtain ⟨t, ht⟩ := Quotient.exists_rep σ.1.1; rw [← ht] at hmem
      exact hBne (treeSubLabelSets_nonempty_mem hmem)
    rw [hzero, Matrix.rank_zero]; exact Nat.zero_le _

/-- **FLOS '20 Theorem 16 (`flos20_thm16_comm_global_rank_le`):**
Over every field `F`, for ANY circuit `C : NonAssocCircuit F (Fin d × Fin n)` (even with squaring
gates `v₁ × v₁`), if every commutative parse tree `σ ∈ commParseTrees C.evalCommOut` spans a subset
at distance at most `δ` from `A`, then (independent of `|PT(C)|`!)
`(partDerivMat (smAssocProj C.evalCommOut) A).rank ≤ 2 ^ d * n ^ δ * C.size`. -/
theorem flos20_thm16_comm_global_rank_le {F : Type*} [Field F] {d n : Nat}
    (C : NonAssocCircuit F (Fin d × Fin n)) (A : Finset (Fin d)) (δ : Nat)
    (hdist : ∀ σ ∈ commParseTrees C.evalCommOut, commShapeDist A σ ≤ δ) :
    (partDerivMat (smAssocProj C.evalCommOut) A).rank ≤ 2 ^ d * n ^ δ * C.size := by
  classical
  by_cases hn0 : n = 0
  · subst hn0
    by_cases hA : A.Nonempty
    · obtain ⟨i, hi⟩ := hA
      have _ : IsEmpty ({ j : Fin d // j ∈ A } → Fin 0) := ⟨fun v => Fin.elim0 (v ⟨i, hi⟩)⟩
      have hle := Matrix.rank_le_card_width (partDerivMat (smAssocProj C.evalCommOut) A)
      rw [Fintype.card_eq_zero] at hle; exact Nat.le_trans hle (Nat.zero_le _)
    · by_cases hd0 : d = 0
      · subst hd0
        have hzero : partDerivMat (smAssocProj C.evalCommOut) A = 0 := by
          ext u v; simp only [partDerivMat, Matrix.of_apply, smAssocProj, Matrix.zero_apply]
          refine Finset.sum_eq_zero fun σ _ => ?_
          obtain ⟨t, ht⟩ := Quotient.exists_rep σ.1.1
          have ht1 := t.one_le_deg; have h0 := σ.2.1; rw [← ht] at h0; change t.deg = 0 at h0; omega
        rw [hzero, Matrix.rank_zero]; exact Nat.zero_le _
      · have hAc : Aᶜ.Nonempty := ⟨⟨0, Nat.pos_of_ne_zero hd0⟩, by
          simp only [Finset.mem_compl]; intro hm; exact hA ⟨_, hm⟩⟩
        obtain ⟨i, hi⟩ := hAc
        have _ : IsEmpty ({ j : Fin d // j ∉ A } → Fin 0) :=
          ⟨fun u => Fin.elim0 (u ⟨i, by simpa using hi⟩)⟩
        have hle := Matrix.rank_le_card_height (partDerivMat (smAssocProj C.evalCommOut) A)
        rw [Fintype.card_eq_zero] at hle; exact Nat.le_trans hle (Nat.zero_le _)
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  let eSub := Fintype.equivFin (Finset (Fin d))
  let M := Fintype.card (Finset (Fin d))
  let key : Finset (Fin d) → Nat := fun B => setDist A B * M + (eSub B).val
  have hkey_inj : Function.Injective key := fun B₁ B₂ h => by
    have h1 : (eSub B₁).val < M := (eSub B₁).isLt
    have h2 : (eSub B₂).val < M := (eSub B₂).isLt
    have hmod : (eSub B₁).val = (eSub B₂).val := by
      have hm := congrArg (· % M) h
      simp only [key, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hm
      exact hm
    exact eSub.injective (Fin.ext hmod)
  have hkey_dist : ∀ B₁ B₂ : Finset (Fin d), key B₁ ≤ key B₂ → setDist A B₁ ≤ setDist A B₂ := by
    intro B₁ B₂ hle; have h1 := (eSub B₁).isLt; have h2 := (eSub B₂).isLt
    dsimp only [key] at hle; by_contra hgt; push Not at hgt
    have hmul : (setDist A B₂ + 1) * M ≤ setDist A B₁ * M := Nat.mul_le_mul_right M hgt
    rw [Nat.add_mul, one_mul] at hmul; omega
  let closeSub : Finset (Finset (Fin d)) := Finset.univ.filter fun B => setDist A B ≤ δ
  have hsum_poly : smAssocProj C.evalCommOut =
      fun w => ∑ B ∈ closeSub, subsetGroupPoly key C.evalCommOut B w := by
    funext w; rw [smAssocProj_eq_sum_commParseTrees]
    have hmaps : ∀ σ ∈ commParseTrees C.evalCommOut, minKeySubset key σ ∈ closeSub := by
      intro σ hσ; simp only [closeSub, Finset.mem_filter, Finset.mem_univ, true_and]
      obtain ⟨S, hS, hSle⟩ := (commShapeDist_le_iff A σ δ).mp (hdist σ hσ)
      exact (hkey_dist _ _ ((minKeySubset_spec key σ).2 S hS)).trans hSle
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun B _ => ?_; unfold subsetGroupPoly
    refine Finset.sum_subset (fun σ hσ => ?_) (fun σ hσ hns => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢; exact hσ.2
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ hns
      have hnot : σ ∉ commParseTrees C.evalCommOut := fun hm => hns ⟨hm, hσ⟩
      simp only [commParseTrees, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_not] at hnot
      exact hnot w
  have hmat : partDerivMat (smAssocProj C.evalCommOut) A =
      ∑ B ∈ closeSub, partDerivMat (subsetGroupPoly key C.evalCommOut B) A := by
    ext u v; rw [Matrix.sum_apply, hsum_poly]; rfl
  rw [hmat]
  have hcard_le : closeSub.card ≤ 2 ^ d := by
    calc closeSub.card ≤ Fintype.card (Finset (Fin d)) := Finset.card_le_univ closeSub
      _ = 2 ^ d := by rw [Fintype.card_finset, Fintype.card_fin]
  calc (∑ B ∈ closeSub, partDerivMat (subsetGroupPoly key C.evalCommOut B) A).rank
      ≤ ∑ B ∈ closeSub, (partDerivMat (subsetGroupPoly key C.evalCommOut B) A).rank :=
        matrix_rank_finset_sum_le _ _
    _ ≤ ∑ _B ∈ closeSub, n ^ δ * C.size := by
        refine Finset.sum_le_sum fun B hB => ?_
        have hBdist : setDist A B ≤ δ := (Finset.mem_filter.mp hB).2
        calc (partDerivMat (subsetGroupPoly key C.evalCommOut B) A).rank
            ≤ (Fintype.card (Fin n)) ^ setDist A B *
                (partDerivMat (subsetGroupPoly key C.evalCommOut B) B).rank :=
              flos20_lemma9_partDeriv_dist_le _ A B
          _ ≤ n ^ δ * (commHankelBlock B C.evalCommOut).rank := by
              rw [Fintype.card_fin]
              exact Nat.mul_le_mul (Nat.pow_le_pow_right hn_pos hBdist)
                (flos20_lemma29_comm_subset_hankel_rank_le key hkey_inj C.evalCommOut B)
          _ ≤ n ^ δ * C.size := Nat.mul_le_mul_left _ (flos20_comm_hankelBlock_lb C B)
    _ = closeSub.card * (n ^ δ * C.size) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 2 ^ d * (n ^ δ * C.size) := Nat.mul_le_mul_right _ hcard_le
    _ = 2 ^ d * n ^ δ * C.size := by rw [Nat.mul_assoc]

end PNP.FLOS20ParseTreeHankelDecompCore
