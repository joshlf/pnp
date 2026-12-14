/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SigmaPiSigmaIsotropicCore
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

/-!
# Complex and Characteristic-`≠ 2` Exact `ΣΠΣ` Circuit Complexity of `S^2_n`

This module formalizes Sections 3.3 and 4.3 of Jaikumar Radhakrishnan, Pranab Sen, and Sundar
Vishwanathan, *"Depth-3 Arithmetic Circuits for `S^2_n(X)` and Extensions of the Graham–Pollak
Theorem"* (*FSTTCS 2000*, LNCS 1974, `https://doi.org/10.1007/3-540-44450-5_14`,
`https://arxiv.org/abs/cs/0110031`), establishing exact top fan-in bounds `⌈n/2⌉ = (n + 1) / 2`
over `ℂ` and square-root-closed / algebraically closed fields of characteristic `≠ 2`, together
with all structural lemmas and negative controls:

1. **Homogeneous Upper Bounds (`Lemma 6`, `Lemma 7`, `Theorem 5`, Section 1):**
   - `lemma6OddCircuit` (`Lemma 6`): constructs a `(k + 1)`-gate homogeneous degree-2 `ΣΠΣ`
     circuit for `esym F (2 * k + 1) 2` over any field `F` with `(2 : F) ≠ 0` and a square root
     `i` of `-1`.
   - `lemma7EvenCircuit` (`Lemma 7`): constructs a `k`-gate homogeneous degree-2 `ΣΠΣ` circuit for
     `esym F (2 * k) 2` over any field `F` with `(2 : F) ≠ 0`, square roots of `-1` and `2`, and
     either `(2 * k : F) = 0` (via the explicit degenerate branch `w = i / 2`, avoiding division
     by `2 * k` and requiring no square root of `2 * k - 1`) or `(2 * k : F) ≠ 0` together with
     a square root of `2 * k - 1`.
   - Constructs the finite field `F9` (`GF(9) = ZMod 3[i]`) and verifies the `2 * k = 0`
     degenerate branch concretely at `k = 3, n = 6` (`lemma7_f9_k3_degenerate_branch_witness`).
   - `Theorem 5`: establishes the `⌈n/2⌉` homogeneous upper bound for all `n` over every
     square-root-closed field of characteristic `≠ 2`, every algebraically closed field of
     characteristic `≠ 2`, and concretely over `ℂ` (`theorem5_complex_upper_bound`).
2. **Isotropic Dimension Bounds, Exact Determinants, and `Lemmas 10–13` (Section 2):**
   - Deduces `finrank F W ≤ k` for every `IsSym2Isotropic` subspace when `n = 2 * k` (arbitrary
     field) and when `n = 2 * k + 1` with `(2 * k : F) ≠ 0` (via `W = (W ∩ ker s)^⊥` forcing the
     all-ones vector into `W`).
   - Proves the characteristic-free determinant identities
     `det (allOnesMat F m - 1) = (-1)^(m - 1) * (m - 1)` (`1 ≤ m`) and
     `det (1 + allOnesMat F m) = m + 1`, plus `pdDimEq F 1 (esym F (k + 1) 2) = k + 1` when
     `(k : F) ≠ 0` (connecting `Lemma 10` to `Depth3HomogeneousCircuitAndPDCore.pdDimEq`).
   - Proves `Lemmas 10, 11, 12, 13` on non-vanishing of block substitutions into `esym F n 2`.
3. **Unrestricted Lower Bounds (`Theorem 7`), Negative Controls, and `ℂ` vs `ℝ` Gap (Section 3):**
   - Proves `Theorem 7` (`(n + 1) / 2 ≤ C.size` strictly guarded by `2 ≤ n`) over characteristic-`0`
     fields, `ℂ`, and general characteristic-`≠ 2` fields when `Even n ∨ (2 * (n / 2) : F) ≠ 0`.
   - Proves the `n = 1` negative control (`theorem7_n1_negative_control`, `esym F 1 2 = 0`
     computed in `0 < 1 = (1 + 1) / 2` gates) showing the `2 ≤ n` guard is strictly necessary.
   - Exhibits an explicit `6`-dimensional `IsSym2Isotropic` subspace of `(ZMod 5)^11`
     (`zmod5_n11_isotropic_dim6_witness`, `k = 5, 2 * k = 0`), proving sharpness of `(2 * k : F) ≠ 0`.
   - Combines `Theorems 5, 7, 8` into the exact `ℂ` vs `ℝ`/`ℚ` separation `⌈n/2⌉ < n - 1` for
     every `n ≥ 4`.
-/

set_option autoImplicit false

namespace PNP.SigmaPiSigmaComplexLB

open scoped BigOperators Matrix
open PNP.AlgebraicNaturalProofsCore
open PNP.Depth3HomogeneousCircuitAndPDCore
open PNP.NisanWigdersonESymDepth3LB
open PNP.ShpilkaWigdersonDepth3CircuitCore
open PNP.SigmaPiSigmaIsotropicCore

/-! ## Section 1: Homogeneous Upper Bounds (`Lemma 6`, `Lemma 7`, `F9` Witness, `Theorem 5`) -/

/-- Characteristic-free polynomial identity
`(2 : MvPolynomial (Fin n) F) * esym F n 2 = (powerSum F n 1) ^ 2 - powerSum F n 2`. -/
theorem two_mul_esym_two_eq_powerSum (F : Type) [CommRing F] (n : Nat) :
    (2 : MvPolynomial (Fin n) F) * esym F n 2 =
      powerSum F n 1 ^ 2 - powerSum F n 2 := by
  have hnew := newton_esym_powerSum_identity (n := n) (F := F) (d := 2) (by omega)
  have hIcc2 : Finset.Icc 1 2 = {1, 2} := by ext k; simp; omega
  rw [hIcc2, Finset.sum_pair (by omega)] at hnew
  simp only [Nat.sub_self, pow_zero, one_mul, Nat.reduceSub, pow_one, MvPolynomial.esymm_zero,
    mul_one] at hnew
  have hes1 : esym F n 1 = powerSum F n 1 := by
    rw [esym, ← esymmOn_univ, esymmOn, powerSum]
    simp only [pow_one]
    rw [Finset.powersetCard_one]
    simp
  rw [hes1] at hnew
  simpa [pow_two, sub_eq_add_neg] using hnew

/-- Helper pairing a sum over `Fin (2 * k)` into `k` consecutive pairs `(2 * m, 2 * m + 1)`. -/
private theorem sum_fin_two_mul {M : Type} [AddCommMonoid M] (k : Nat) (f : Fin (2 * k) → M) :
    (∑ j : Fin (2 * k), f j) =
      ∑ m : Fin k, (f ⟨2 * m.val, by omega⟩ + f ⟨2 * m.val + 1, by omega⟩) := by
  let e : Fin k × Fin 2 ≃ Fin (2 * k) :=
    { toFun := fun p => ⟨2 * p.1.val + p.2.val, by omega⟩
      invFun := fun j => (⟨j.val / 2, by omega⟩, ⟨j.val % 2, Nat.mod_lt _ (by omega)⟩)
      left_inv := fun ⟨m, b⟩ => by
        apply Prod.ext
        · apply Fin.ext; dsimp; omega
        · apply Fin.ext; dsimp; omega
      right_inv := fun j => by
        apply Fin.ext; dsimp; omega }
  rw [← Equiv.sum_comp e f, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Fin.sum_univ_two]
  rfl

/-- Explicit `(k + 1)`-gate homogeneous degree-2 `ΣΠΣ` circuit for `S^2_{2k+1}` (`Lemma 6`) over
any field `F` with a square root `i` of `-1`. -/
noncomputable def lemma6OddCircuit (F : Type) [Field F] (i : F) (k : Nat) :
    HomogSigmaPiSigma F (2 * k + 1) 2 where
  gates :=
    { coeff := (2 : F)⁻¹
      factors := fun s =>
        if s = 0 then
          ⟨fun j => if j = 0 then 0 else 1⟩
        else
          ⟨fun j => if j = 0 then 2 else 1⟩ } ::
    (List.finRange k).map fun m =>
      { coeff := -((2 : F)⁻¹)
        factors := fun s =>
          if s = 0 then
            ⟨fun j =>
              if j.val = 2 * m.val + 1 then 1
              else if j.val = 2 * m.val + 2 then i else 0⟩
          else
            ⟨fun j =>
              if j.val = 2 * m.val + 1 then 1
              else if j.val = 2 * m.val + 2 then -i else 0⟩ }

/-- `lemma6OddCircuit F i k` has exact top fan-in `k + 1`. -/
@[simp] theorem lemma6OddCircuit_size (F : Type) [Field F] (i : F) (k : Nat) :
    (lemma6OddCircuit F i k).size = k + 1 := by
  simp [lemma6OddCircuit, HomogSigmaPiSigma.size]

/-- **`Lemma 6` (Odd `n = 2k + 1` Upper Bound):**
Over any field `F` with `(2 : F) ≠ 0` and `i ^ 2 = -1`, `lemma6OddCircuit F i k` computes
`esym F (2 * k + 1) 2` in `k + 1` homogeneous degree-2 multiplication gates. -/
theorem lemma6OddCircuit_eval (F : Type) [Field F] (h2 : (2 : F) ≠ 0)
    (i : F) (hi : i ^ 2 = -1) (k : Nat) :
    (lemma6OddCircuit F i k).eval = esym F (2 * k + 1) 2 := by
  let S' : MvPolynomial (Fin (2 * k + 1)) F :=
    ∑ j : Fin (2 * k), MvPolynomial.X j.succ
  have hpow1 : powerSum F (2 * k + 1) 1 = MvPolynomial.X 0 + S' := by
    unfold powerSum
    simp only [pow_one]
    rw [Fin.sum_univ_succ]
  have hpow2 :
      powerSum F (2 * k + 1) 2 =
        (MvPolynomial.X (0 : Fin (2 * k + 1)) : MvPolynomial (Fin (2 * k + 1)) F) ^ 2 +
        ∑ m : Fin k,
          ((MvPolynomial.X ⟨2 * m.val + 1, by omega⟩ : MvPolynomial (Fin (2 * k + 1)) F) ^ 2 +
           (MvPolynomial.X ⟨2 * m.val + 2, by omega⟩ : MvPolynomial (Fin (2 * k + 1)) F) ^ 2) := by
    unfold powerSum
    rw [Fin.sum_univ_succ]
    congr 1
    rw [sum_fin_two_mul k (fun j : Fin (2 * k) =>
      (MvPolynomial.X j.succ : MvPolynomial (Fin (2 * k + 1)) F) ^ 2)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rfl
  have hgate0 :
      (HomogProdGate.toMvPoly
        { coeff := (2 : F)⁻¹
          factors := fun s : Fin 2 =>
            if s = 0 then ⟨fun j : Fin (2 * k + 1) => if j = 0 then 0 else 1⟩
            else ⟨fun j : Fin (2 * k + 1) => if j = 0 then 2 else 1⟩ }) =
        MvPolynomial.C ((2 : F)⁻¹) * (powerSum F (2 * k + 1) 1 ^ 2 -
          (MvPolynomial.X (0 : Fin (2 * k + 1)) : MvPolynomial (Fin (2 * k + 1)) F) ^ 2) := by
    unfold HomogProdGate.toMvPoly HomogLinearForm.toMvPoly
    rw [Fin.prod_univ_two]
    simp only [↓reduceIte, (by decide : (1 : Fin 2) ≠ 0)]
    have hf0 :
        (∑ j : Fin (2 * k + 1), MvPolynomial.C (if j = 0 then (0 : F) else 1) *
          MvPolynomial.X j) = S' := by
      rw [Fin.sum_univ_succ]
      simp only [↓reduceIte, map_zero, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hne : j.succ ≠ 0 := Fin.succ_ne_zero j
      simp [hne]
    have hf1 :
        (∑ j : Fin (2 * k + 1), MvPolynomial.C (if j = 0 then (2 : F) else 1) *
          MvPolynomial.X j) = 2 * MvPolynomial.X 0 + S' := by
      rw [Fin.sum_univ_succ]
      simp only [↓reduceIte, map_ofNat]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have hne : j.succ ≠ 0 := Fin.succ_ne_zero j
      simp [hne]
    rw [hf0, hf1, hpow1]
    ring
  have hgateM : ∀ m : Fin k,
      (HomogProdGate.toMvPoly
        { coeff := -((2 : F)⁻¹)
          factors := fun s : Fin 2 =>
            if s = 0 then
              ⟨fun j : Fin (2 * k + 1) =>
                if j.val = 2 * m.val + 1 then 1
                else if j.val = 2 * m.val + 2 then i else 0⟩
            else
              ⟨fun j : Fin (2 * k + 1) =>
                if j.val = 2 * m.val + 1 then 1
                else if j.val = 2 * m.val + 2 then -i else 0⟩ }) =
        MvPolynomial.C (-((2 : F)⁻¹)) *
          ((MvPolynomial.X ⟨2 * m.val + 1, by omega⟩ : MvPolynomial (Fin (2 * k + 1)) F) ^ 2 +
           (MvPolynomial.X ⟨2 * m.val + 2, by omega⟩ : MvPolynomial (Fin (2 * k + 1)) F) ^ 2) := by
    intro m
    let idx1 : Fin (2 * k + 1) := ⟨2 * m.val + 1, by omega⟩
    let idx2 : Fin (2 * k + 1) := ⟨2 * m.val + 2, by omega⟩
    have hidxne : idx1 ≠ idx2 := by
      intro h; have hv := congrArg Fin.val h; dsimp [idx1, idx2] at hv; omega
    have hlin : ∀ (c : F),
        (∑ j : Fin (2 * k + 1), MvPolynomial.C
          (if j.val = 2 * m.val + 1 then (1 : F)
           else if j.val = 2 * m.val + 2 then c else 0) * MvPolynomial.X j) =
          MvPolynomial.X idx1 + MvPolynomial.C c * MvPolynomial.X idx2 := by
      intro c
      have hsplit : ∀ j : Fin (2 * k + 1),
          MvPolynomial.C (if j.val = 2 * m.val + 1 then (1 : F)
            else if j.val = 2 * m.val + 2 then c else 0) * MvPolynomial.X j =
          (if j = idx1 then MvPolynomial.X idx1 else 0) +
          (if j = idx2 then MvPolynomial.C c * MvPolynomial.X idx2 else 0) := by
        intro j
        by_cases h1 : j = idx1
        · subst h1
          simp [idx1, hidxne]
        · have h1v : j.val ≠ 2 * m.val + 1 := fun hv => h1 (Fin.ext hv)
          by_cases h2 : j = idx2
          · subst h2
            simp [idx2, h1]
          · have h2v : j.val ≠ 2 * m.val + 2 := fun hv => h2 (Fin.ext hv)
            simp [h1, h2, h1v, h2v]
      simp_rw [hsplit, Finset.sum_add_distrib]
      simp
    unfold HomogProdGate.toMvPoly HomogLinearForm.toMvPoly
    rw [Fin.prod_univ_two]
    simp only [↓reduceIte, (by decide : (1 : Fin 2) ≠ 0)]
    rw [hlin i, hlin (-i)]
    congr 1
    have hCi : (MvPolynomial.C i : MvPolynomial (Fin (2 * k + 1)) F) ^ 2 = -1 := by
      rw [← map_pow, hi, map_neg, map_one]
    calc
      (MvPolynomial.X idx1 + MvPolynomial.C i * MvPolynomial.X idx2) *
          (MvPolynomial.X idx1 + MvPolynomial.C (-i) * MvPolynomial.X idx2)
          = MvPolynomial.X idx1 ^ 2 -
              (MvPolynomial.C i : MvPolynomial (Fin (2 * k + 1)) F) ^ 2 *
                MvPolynomial.X idx2 ^ 2 := by
            rw [map_neg]; ring
      _ = MvPolynomial.X idx1 ^ 2 + MvPolynomial.X idx2 ^ 2 := by
            rw [hCi]; ring
  unfold lemma6OddCircuit HomogSigmaPiSigma.eval
  simp only [List.map_cons, List.sum_cons, List.map_map, ← Fin.sum_univ_def]
  rw [hgate0]
  have hsumM :
      (∑ m : Fin k, ((HomogProdGate.toMvPoly (F := F) (n := 2 * k + 1) (d := 2)) ∘
          fun m : Fin k =>
            { coeff := -((2 : F)⁻¹)
              factors := fun s : Fin 2 =>
                if s = 0 then
                  ⟨fun j =>
                    if j.val = 2 * m.val + 1 then 1
                    else if j.val = 2 * m.val + 2 then i else 0⟩
                else
                  ⟨fun j =>
                    if j.val = 2 * m.val + 1 then 1
                    else if j.val = 2 * m.val + 2 then -i else 0⟩ }) m) =
        MvPolynomial.C (-((2 : F)⁻¹)) *
          ∑ m : Fin k,
            ((MvPolynomial.X ⟨2 * m.val + 1, by omega⟩ : MvPolynomial (Fin (2 * k + 1)) F) ^ 2 +
             (MvPolynomial.X ⟨2 * m.val + 2, by omega⟩ : MvPolynomial (Fin (2 * k + 1)) F) ^ 2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => hgateM m
  rw [hsumM]
  have hcomb :
      MvPolynomial.C ((2 : F)⁻¹) * (powerSum F (2 * k + 1) 1 ^ 2 -
        (MvPolynomial.X (0 : Fin (2 * k + 1)) : MvPolynomial (Fin (2 * k + 1)) F) ^ 2) +
      MvPolynomial.C (-((2 : F)⁻¹)) *
        ∑ m : Fin k,
          ((MvPolynomial.X ⟨2 * m.val + 1, by omega⟩ : MvPolynomial (Fin (2 * k + 1)) F) ^ 2 +
           (MvPolynomial.X ⟨2 * m.val + 2, by omega⟩ : MvPolynomial (Fin (2 * k + 1)) F) ^ 2) =
      MvPolynomial.C ((2 : F)⁻¹) *
        (powerSum F (2 * k + 1) 1 ^ 2 - powerSum F (2 * k + 1) 2) := by
    rw [hpow2, map_neg]
    ring
  rw [hcomb, ← two_mul_esym_two_eq_powerSum]
  have hC2 : (2 : MvPolynomial (Fin (2 * k + 1)) F) = MvPolynomial.C (2 : F) := by
    rw [map_ofNat]
  rw [hC2, ← mul_assoc, ← map_mul, inv_mul_cancel₀ h2, map_one, one_mul]

/-- The `Lemma 7` shift-parameter equation `(i - w) ^ 2 + (2 * k - 1) * w ^ 2 = 0` ensuring
the shifted vectors `z_j = i * e_j - (w, ..., w)` have dot-product length `0`. -/
def lemma7QuadEq {F : Type} [CommRing F] (k : Nat) (i w : F) : Prop :=
  (i - w) ^ 2 + ((2 * k : F) - 1) * w ^ 2 = 0

/-- Algebraic reformulation of `lemma7QuadEq`: when `i ^ 2 = -1`,
`(i - w)^2 + (2k - 1) w^2 = 0 ↔ 2k w^2 - 2 i w = 1`. -/
theorem lemma7QuadEq_iff {F : Type} [CommRing F] (k : Nat) {i : F} (hi : i ^ 2 = -1) (w : F) :
    lemma7QuadEq k i w ↔ (2 * k : F) * w ^ 2 - 2 * i * w = 1 := by
  unfold lemma7QuadEq
  have hexp :
      (i - w) ^ 2 + ((2 * k : F) - 1) * w ^ 2 =
        ((2 * k : F) * w ^ 2 - 2 * i * w) - 1 := by
    calc
      (i - w) ^ 2 + ((2 * k : F) - 1) * w ^ 2
          = i ^ 2 + (2 * k : F) * w ^ 2 - 2 * i * w := by ring
      _ = (-1) + (2 * k : F) * w ^ 2 - 2 * i * w := by rw [hi]
      _ = ((2 * k : F) * w ^ 2 - 2 * i * w) - 1 := by ring
  rw [hexp, sub_eq_zero]

/-- **Degenerate `2k = 0` Branch of `Lemma 7` (`lemma7QuadEq_of_two_mul_eq_zero`):**
When `(2 : F) ≠ 0`, `i ^ 2 = -1`, and `(2 * k : F) = 0`, the quadratic equation degenerates to
`-2 * i * w - 1 = 0` and is solved explicitly by `w = i * (2 : F)⁻¹` without dividing by `2 * k`
or requiring any square root of `2 * k - 1`. -/
theorem lemma7QuadEq_of_two_mul_eq_zero {F : Type} [Field F] (h2 : (2 : F) ≠ 0)
    (k : Nat) (h2k : (2 * k : F) = 0) {i : F} (hi : i ^ 2 = -1) :
    lemma7QuadEq k i (i * (2 : F)⁻¹) := by
  rw [lemma7QuadEq_iff k hi, h2k, zero_mul, zero_sub]
  have h1 : 2 * i * (i * (2 : F)⁻¹) = (2 * (2 : F)⁻¹) * i ^ 2 := by ring
  rw [h1, mul_inv_cancel₀ h2, one_mul, hi, neg_neg]

/-- Generic `2k ≠ 0` branch of `Lemma 7`: when `(2 * k : F) ≠ 0`, `i ^ 2 = -1`, and
`s ^ 2 = 2 * k - 1`, `w = (i + s) * (2 * k : F)⁻¹` solves `lemma7QuadEq k i w`. -/
theorem lemma7QuadEq_of_sqrt {F : Type} [Field F] (k : Nat) (h2k : (2 * k : F) ≠ 0)
    {i s : F} (hi : i ^ 2 = -1) (hs : s ^ 2 = (2 * k : F) - 1) :
    lemma7QuadEq k i ((i + s) * (2 * k : F)⁻¹) := by
  rw [lemma7QuadEq_iff k hi]
  have hmul :
      ((2 * k : F) * ((i + s) * (2 * k : F)⁻¹) ^ 2 - 2 * i * ((i + s) * (2 * k : F)⁻¹)) *
        (2 * k : F) = (2 * k : F) := by
    have hinv : (2 * k : F)⁻¹ * (2 * k : F) = 1 := inv_mul_cancel₀ h2k
    calc
      ((2 * k : F) * ((i + s) * (2 * k : F)⁻¹) ^ 2 - 2 * i * ((i + s) * (2 * k : F)⁻¹)) *
          (2 * k : F)
          = (i + s) ^ 2 * ((2 * k : F)⁻¹ * (2 * k : F)) * ((2 * k : F)⁻¹ * (2 * k : F)) -
              2 * i * (i + s) * ((2 * k : F)⁻¹ * (2 * k : F)) := by ring
      _ = (i + s) ^ 2 - 2 * i * (i + s) := by rw [hinv]; ring
      _ = s ^ 2 - i ^ 2 := by ring
      _ = ((2 * k : F) - 1) - (-1) := by rw [hs, hi]
      _ = (2 * k : F) := by ring
  exact mul_right_cancel₀ h2k (by simpa [one_mul] using hmul)

/-- Existence of a valid `Lemma 7` shift parameter `w : F` covering both `(2 * k : F) = 0` and
`(2 * k : F) ≠ 0` branches. -/
theorem exists_lemma7Param {F : Type} [Field F] (h2 : (2 : F) ≠ 0) (k : Nat)
    {i : F} (hi : i ^ 2 = -1)
    (hbranch : (2 * k : F) = 0 ∨ ∃ s : F, s ^ 2 = (2 * k : F) - 1) :
    ∃ w : F, lemma7QuadEq k i w := by
  by_cases h2k : (2 * k : F) = 0
  · exact ⟨i * (2 : F)⁻¹, lemma7QuadEq_of_two_mul_eq_zero h2 k h2k hi⟩
  · rcases hbranch with h0 | ⟨s, hs⟩
    · exact absurd h0 h2k
    · exact ⟨(i + s) * (2 * k : F)⁻¹, lemma7QuadEq_of_sqrt k h2k hi hs⟩

/-- Shifted complex-orthogonal vector `z_j = i * e_j - (w, ..., w) ∈ F^{2k}` from `Lemma 7`. -/
def lemma7ShiftVec {F : Type} [CommRing F] (i w : F) {k : Nat} (j t : Fin (2 * k)) : F :=
  (if t = j then i else 0) - w

/-- Explicit `k`-gate homogeneous degree-2 `ΣΠΣ` circuit `lemma7EvenCircuit F i r2 w k` for
`S^2_{2k}` (`Lemma 7`), obtained by transforming `lemma7ShiftVec i w` through the block-diagonal
eigenbasis matrix `N = r2⁻¹ * [[1, i], [1, -i]]`. -/
noncomputable def lemma7EvenCircuit (F : Type) [Field F] (i r2 w : F) (k : Nat) :
    HomogSigmaPiSigma F (2 * k) 2 where
  gates :=
    (List.finRange k).map fun m =>
      { coeff := 1
        factors := fun s =>
          if s = 0 then
            ⟨fun j => r2⁻¹ * (lemma7ShiftVec i w j ⟨2 * m.val, by omega⟩ +
              i * lemma7ShiftVec i w j ⟨2 * m.val + 1, by omega⟩)⟩
          else
            ⟨fun j => r2⁻¹ * (lemma7ShiftVec i w j ⟨2 * m.val, by omega⟩ -
              i * lemma7ShiftVec i w j ⟨2 * m.val + 1, by omega⟩)⟩ }

/-- `lemma7EvenCircuit F i r2 w k` has exact top fan-in `k`. -/
@[simp] theorem lemma7EvenCircuit_size (F : Type) [Field F] (i r2 w : F) (k : Nat) :
    (lemma7EvenCircuit F i r2 w k).size = k := by
  simp [lemma7EvenCircuit, HomogSigmaPiSigma.size]

/-- **`Lemma 7` (Even `n = 2k` Upper Bound):**
Over any field `F` with `(2 : F) ≠ 0`, `i ^ 2 = -1`, `r2 ^ 2 = 2`, and `lemma7QuadEq k i w`,
`lemma7EvenCircuit F i r2 w k` computes `esym F (2 * k) 2` in `k` homogeneous degree-2
multiplication gates. -/
theorem lemma7EvenCircuit_eval (F : Type) [Field F] (h2 : (2 : F) ≠ 0) {k : Nat}
    (i r2 w : F) (hi : i ^ 2 = -1) (hr2 : r2 ^ 2 = 2) (hw : lemma7QuadEq k i w) :
    (lemma7EvenCircuit F i r2 w k).eval = esym F (2 * k) 2 := by
  have hr2ne : r2 ≠ 0 := by
    intro h0; rw [h0, zero_pow (by omega)] at hr2; exact h2 hr2.symm
  have hinv2 : r2⁻¹ * r2⁻¹ = (2 : F)⁻¹ := by
    have hmul : (r2⁻¹ * r2⁻¹) * 2 = 1 := by
      rw [← hr2]
      calc
        r2⁻¹ * r2⁻¹ * r2 ^ 2 = (r2⁻¹ * r2) * (r2⁻¹ * r2) := by ring
        _ = 1 * 1 := by rw [inv_mul_cancel₀ hr2ne]
        _ = 1 := one_mul 1
    exact mul_right_cancel₀ h2 (by rw [hmul, inv_mul_cancel₀ h2])
  let a : Fin k → Fin (2 * k) → F := fun m j =>
    r2⁻¹ * (lemma7ShiftVec i w j ⟨2 * m.val, by omega⟩ +
      i * lemma7ShiftVec i w j ⟨2 * m.val + 1, by omega⟩)
  let b : Fin k → Fin (2 * k) → F := fun m j =>
    r2⁻¹ * (lemma7ShiftVec i w j ⟨2 * m.val, by omega⟩ -
      i * lemma7ShiftVec i w j ⟨2 * m.val + 1, by omega⟩)
  have hdiag : ∀ j : Fin (2 * k), ∑ m : Fin k, a m j * b m j = 0 := by
    intro j
    have hpair : ∀ m : Fin k,
        a m j * b m j =
          (2 : F)⁻¹ * (lemma7ShiftVec i w j ⟨2 * m.val, by omega⟩ ^ 2 +
            lemma7ShiftVec i w j ⟨2 * m.val + 1, by omega⟩ ^ 2) := by
      intro m
      dsimp only [a, b]
      calc
        r2⁻¹ * (lemma7ShiftVec i w j ⟨2 * m.val, by omega⟩ +
            i * lemma7ShiftVec i w j ⟨2 * m.val + 1, by omega⟩) *
          (r2⁻¹ * (lemma7ShiftVec i w j ⟨2 * m.val, by omega⟩ -
            i * lemma7ShiftVec i w j ⟨2 * m.val + 1, by omega⟩))
            = (r2⁻¹ * r2⁻¹) * (lemma7ShiftVec i w j ⟨2 * m.val, by omega⟩ ^ 2 -
                i ^ 2 * lemma7ShiftVec i w j ⟨2 * m.val + 1, by omega⟩ ^ 2) := by ring
        _ = (2 : F)⁻¹ * (lemma7ShiftVec i w j ⟨2 * m.val, by omega⟩ ^ 2 +
              lemma7ShiftVec i w j ⟨2 * m.val + 1, by omega⟩ ^ 2) := by
              rw [hinv2, hi]; ring
    simp_rw [hpair, ← Finset.mul_sum]
    rw [← sum_fin_two_mul k (fun t : Fin (2 * k) => lemma7ShiftVec i w j t ^ 2)]
    have hsum :
        (∑ t : Fin (2 * k), lemma7ShiftVec i w j t ^ 2) =
          (i - w) ^ 2 + ((2 * k : F) - 1) * w ^ 2 := by
      have hsplit : ∀ t : Fin (2 * k),
          lemma7ShiftVec i w j t ^ 2 =
            w ^ 2 + if t = j then (i - w) ^ 2 - w ^ 2 else 0 := by
        intro t
        unfold lemma7ShiftVec
        split_ifs
        · ring
        · ring
      simp_rw [hsplit, Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat]
      ring
    rw [hsum, hw, mul_zero]
  have hoff : ∀ j l : Fin (2 * k), j < l →
      ∑ m : Fin k, (a m j * b m l + a m l * b m j) = 1 := by
    intro j l hjl
    have hne : j ≠ l := ne_of_lt hjl
    have hpair : ∀ m : Fin k,
        a m j * b m l + a m l * b m j =
          lemma7ShiftVec i w j ⟨2 * m.val, by omega⟩ *
            lemma7ShiftVec i w l ⟨2 * m.val, by omega⟩ +
          lemma7ShiftVec i w j ⟨2 * m.val + 1, by omega⟩ *
            lemma7ShiftVec i w l ⟨2 * m.val + 1, by omega⟩ := by
      intro m
      dsimp only [a, b]
      have h2inv : (2 : F) * (r2⁻¹ * r2⁻¹) = 1 := by rw [hinv2, mul_inv_cancel₀ h2]
      calc
        r2⁻¹ * (lemma7ShiftVec i w j ⟨2 * m.val, by omega⟩ +
            i * lemma7ShiftVec i w j ⟨2 * m.val + 1, by omega⟩) *
          (r2⁻¹ * (lemma7ShiftVec i w l ⟨2 * m.val, by omega⟩ -
            i * lemma7ShiftVec i w l ⟨2 * m.val + 1, by omega⟩)) +
        r2⁻¹ * (lemma7ShiftVec i w l ⟨2 * m.val, by omega⟩ +
            i * lemma7ShiftVec i w l ⟨2 * m.val + 1, by omega⟩) *
          (r2⁻¹ * (lemma7ShiftVec i w j ⟨2 * m.val, by omega⟩ -
            i * lemma7ShiftVec i w j ⟨2 * m.val + 1, by omega⟩))
            = (2 * (r2⁻¹ * r2⁻¹)) *
                (lemma7ShiftVec i w j ⟨2 * m.val, by omega⟩ *
                  lemma7ShiftVec i w l ⟨2 * m.val, by omega⟩ -
                i ^ 2 * lemma7ShiftVec i w j ⟨2 * m.val + 1, by omega⟩ *
                  lemma7ShiftVec i w l ⟨2 * m.val + 1, by omega⟩) := by ring
        _ = lemma7ShiftVec i w j ⟨2 * m.val, by omega⟩ *
              lemma7ShiftVec i w l ⟨2 * m.val, by omega⟩ +
            lemma7ShiftVec i w j ⟨2 * m.val + 1, by omega⟩ *
              lemma7ShiftVec i w l ⟨2 * m.val + 1, by omega⟩ := by
              rw [h2inv, hi]; ring
    simp_rw [hpair]
    rw [← sum_fin_two_mul k (fun t : Fin (2 * k) =>
      lemma7ShiftVec i w j t * lemma7ShiftVec i w l t)]
    have hsum :
        (∑ t : Fin (2 * k), lemma7ShiftVec i w j t * lemma7ShiftVec i w l t) =
          (2 * k : F) * w ^ 2 - 2 * i * w := by
      have hsplit : ∀ t : Fin (2 * k),
          lemma7ShiftVec i w j t * lemma7ShiftVec i w l t =
            w ^ 2 + (if t = j then -i * w else 0) + (if t = l then -i * w else 0) := by
        intro t
        unfold lemma7ShiftVec
        by_cases hj : t = j
        · subst hj
          simp [hne]; ring
        · by_cases hl : t = l
          · subst hl
            simp [hne.symm]; ring
          · simp [hj, hl]; ring
      simp_rw [hsplit, Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat]
      ring
    rw [hsum]
    exact (lemma7QuadEq_iff k hi w).mp hw
  unfold lemma7EvenCircuit HomogSigmaPiSigma.eval
  rw [List.map_map, ← Fin.sum_univ_def, esym_two_eq_sum_lt]
  have hgate : ∀ m : Fin k,
      (HomogProdGate.toMvPoly
        { coeff := (1 : F)
          factors := fun s : Fin 2 =>
            if s = 0 then ⟨a m⟩ else ⟨b m⟩ }) =
      (∑ j : Fin (2 * k), MvPolynomial.C (a m j * b m j) *
        (MvPolynomial.X j : MvPolynomial (Fin (2 * k)) F) ^ 2) +
      (∑ j : Fin (2 * k), ∑ l : Fin (2 * k),
        if j < l then
          MvPolynomial.C (a m j * b m l + a m l * b m j) *
            ((MvPolynomial.X j : MvPolynomial (Fin (2 * k)) F) * MvPolynomial.X l)
        else 0) := by
    intro m
    unfold HomogProdGate.toMvPoly HomogLinearForm.toMvPoly
    rw [map_one, one_mul, Fin.prod_univ_two]
    simp only [↓reduceIte, (by decide : (1 : Fin 2) ≠ 0)]
    rw [Finset.sum_mul]
    have hmul : ∀ j : Fin (2 * k),
        MvPolynomial.C (a m j) * (MvPolynomial.X j : MvPolynomial (Fin (2 * k)) F) *
          (∑ l : Fin (2 * k), MvPolynomial.C (b m l) * MvPolynomial.X l) =
        ∑ l : Fin (2 * k), MvPolynomial.C (a m j * b m l) *
          ((MvPolynomial.X j : MvPolynomial (Fin (2 * k)) F) * MvPolynomial.X l) := by
      intro j
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hC : (MvPolynomial.C (a m j * b m l) : MvPolynomial (Fin (2 * k)) F) =
          MvPolynomial.C (a m j) * MvPolynomial.C (b m l) :=
        map_mul (MvPolynomial.C : F →+* MvPolynomial (Fin (2 * k)) F) (a m j) (b m l)
      rw [hC]; ring
    simp_rw [hmul]
    have htri : ∀ j l : Fin (2 * k),
        MvPolynomial.C (a m j * b m l) *
          ((MvPolynomial.X j : MvPolynomial (Fin (2 * k)) F) * MvPolynomial.X l) =
        (if j = l then MvPolynomial.C (a m j * b m l) *
            ((MvPolynomial.X j : MvPolynomial (Fin (2 * k)) F) * MvPolynomial.X l) else 0) +
        (if j < l then MvPolynomial.C (a m j * b m l) *
            ((MvPolynomial.X j : MvPolynomial (Fin (2 * k)) F) * MvPolynomial.X l) else 0) +
        (if l < j then MvPolynomial.C (a m j * b m l) *
            ((MvPolynomial.X j : MvPolynomial (Fin (2 * k)) F) * MvPolynomial.X l) else 0) := by
      intro j l
      rcases lt_trichotomy j l with hlt | rfl | hgt
      · simp [hlt, ne_of_lt hlt, not_lt.mpr (le_of_lt hlt)]
      · simp
      · simp [hgt, ne_of_gt hgt, not_lt.mpr (le_of_lt hgt)]
    conv_lhs => arg 2; ext j; arg 2; ext l; rw [htri j l]
    simp only [Finset.sum_add_distrib]
    rw [add_assoc]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => by simp [pow_two]
    · have hswap :
          (∑ j : Fin (2 * k), ∑ l : Fin (2 * k),
            if l < j then MvPolynomial.C (a m j * b m l) *
              ((MvPolynomial.X j : MvPolynomial (Fin (2 * k)) F) * MvPolynomial.X l) else 0) =
          ∑ j : Fin (2 * k), ∑ l : Fin (2 * k),
            if j < l then MvPolynomial.C (a m l * b m j) *
              ((MvPolynomial.X j : MvPolynomial (Fin (2 * k)) F) * MvPolynomial.X l) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
        split_ifs
        · ring
        · rfl
      rw [hswap, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      split_ifs
      · rw [map_add]; ring
      · simp
  trans ∑ m : Fin k,
      ((∑ j : Fin (2 * k), MvPolynomial.C (a m j * b m j) *
          (MvPolynomial.X j : MvPolynomial (Fin (2 * k)) F) ^ 2) +
       (∑ j : Fin (2 * k), ∑ l : Fin (2 * k),
         if j < l then
           MvPolynomial.C (a m j * b m l + a m l * b m j) *
             ((MvPolynomial.X j : MvPolynomial (Fin (2 * k)) F) * MvPolynomial.X l)
         else 0))
  · exact Finset.sum_congr rfl fun m _ => hgate m
  · rw [Finset.sum_add_distrib]
    have hpart1 :
        (∑ m : Fin k, ∑ j : Fin (2 * k), MvPolynomial.C (a m j * b m j) *
            (MvPolynomial.X j : MvPolynomial (Fin (2 * k)) F) ^ 2) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← Finset.sum_mul, ← map_sum, hdiag j, map_zero, zero_mul]
    have hpart2 :
        (∑ m : Fin k, ∑ j : Fin (2 * k), ∑ l : Fin (2 * k),
          if j < l then
            MvPolynomial.C (a m j * b m l + a m l * b m j) *
              ((MvPolynomial.X j : MvPolynomial (Fin (2 * k)) F) * MvPolynomial.X l)
          else 0) =
        ∑ j : Fin (2 * k), ∑ l : Fin (2 * k),
          if j < l then
            (MvPolynomial.X j : MvPolynomial (Fin (2 * k)) F) * MvPolynomial.X l
          else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hjl : j < l
      · simp only [hjl, ↓reduceIte]
        rw [← Finset.sum_mul, ← map_sum, hoff j l hjl, map_one, one_mul]
      · simp [hjl]
    rw [hpart1, hpart2, zero_add]

/-- Packaged `Lemma 7` upper bound covering both the generic `2 * k ≠ 0` branch (using a square
root of `2 * k - 1`) and the degenerate `2 * k = 0` branch (using `w = i / 2`). -/
theorem lemma7_even_upper_bound (F : Type) [Field F] (h2 : (2 : F) ≠ 0) (k : Nat)
    (hi : ∃ i : F, i ^ 2 = -1) (hr2 : ∃ r2 : F, r2 ^ 2 = 2)
    (hbranch : (2 * k : F) = 0 ∨ ∃ s : F, s ^ 2 = (2 * k : F) - 1) :
    ∃ C : HomogSigmaPiSigma F (2 * k) 2,
      C.toSigmaPiSigma.toMvPoly = esym F (2 * k) 2 ∧ C.size = k := by
  obtain ⟨i, hiEq⟩ := hi
  obtain ⟨r2, hr2Eq⟩ := hr2
  obtain ⟨w, hw⟩ := exists_lemma7Param h2 k hiEq hbranch
  exact ⟨lemma7EvenCircuit F i r2 w k,
    by rw [HomogSigmaPiSigma.toSigmaPiSigma_toMvPoly, lemma7EvenCircuit_eval F h2 i r2 w hiEq hr2Eq hw],
    lemma7EvenCircuit_size F i r2 w k⟩

/-- Explicit finite field `F9 ≃ GF(9) = ZMod 3[i]` (`i ^ 2 = -1 = 2`), used to verify the
`2 * k = 0` degenerate branch of `Lemma 7` at `k = 3, n = 6`. -/
@[ext] structure F9 where
  -- Real coordinate in `ZMod 3`.
  re : ZMod 3
  -- Imaginary coordinate in `ZMod 3` (coefficient of `i` with `i ^ 2 = -1`).
  im : ZMod 3
  deriving DecidableEq

instance : Zero F9 := ⟨⟨0, 0⟩⟩
instance : One F9 := ⟨⟨1, 0⟩⟩
instance : Add F9 := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Neg F9 := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance : Sub F9 := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance : Mul F9 := ⟨fun x y => ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩⟩

@[simp] private theorem f9_zero_re : (0 : F9).re = 0 := rfl
@[simp] private theorem f9_zero_im : (0 : F9).im = 0 := rfl
@[simp] private theorem f9_one_re : (1 : F9).re = 1 := rfl
@[simp] private theorem f9_one_im : (1 : F9).im = 0 := rfl
@[simp] private theorem f9_add_re (x y : F9) : (x + y).re = x.re + y.re := rfl
@[simp] private theorem f9_add_im (x y : F9) : (x + y).im = x.im + y.im := rfl
@[simp] private theorem f9_neg_re (x : F9) : (-x).re = -x.re := rfl
@[simp] private theorem f9_neg_im (x : F9) : (-x).im = -x.im := rfl
@[simp] private theorem f9_sub_re (x y : F9) : (x - y).re = x.re - y.re := rfl
@[simp] private theorem f9_sub_im (x y : F9) : (x - y).im = x.im - y.im := rfl
@[simp] private theorem f9_mul_re (x y : F9) : (x * y).re = x.re * y.re - x.im * y.im := rfl
@[simp] private theorem f9_mul_im (x y : F9) : (x * y).im = x.re * y.im + x.im * y.re := rfl

/-- Explicit `CommRing` instance on `F9 = ZMod 3[i]`. -/
instance : CommRing F9 where
  nsmul := nsmulRec
  zsmul := zsmulRec
  npow := npowRec
  add_assoc x y z := by ext <;> simp <;> ring
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  add_comm x y := by ext <;> simp <;> ring
  neg_add_cancel x := by ext <;> simp
  sub_eq_add_neg x y := by ext <;> simp <;> ring
  mul_assoc x y z := by ext <;> simp <;> ring
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  left_distrib x y z := by ext <;> simp <;> ring
  right_distrib x y z := by ext <;> simp <;> ring
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp
  mul_comm x y := by ext <;> simp <;> ring

private theorem f9_norm_mul_self (a b : ZMod 3) (h : ¬ (a = 0 ∧ b = 0)) :
    (a * a + b * b) * (a * a + b * b) = 1 := by
  fin_cases a <;> fin_cases b <;> first | exact absurd ⟨rfl, rfl⟩ h | decide

/-- Explicit `Field` instance on `F9 = ZMod 3[i]` (using `d⁻¹ = d` in `ZMod 3`). -/
instance : Field F9 where
  inv x :=
    let d : ZMod 3 := x.re * x.re + x.im * x.im
    ⟨x.re * d, -x.im * d⟩
  exists_pair_ne := ⟨⟨0, 0⟩, ⟨1, 0⟩, by decide⟩
  mul_inv_cancel x hx := by
    have hne : ¬ (x.re = 0 ∧ x.im = 0) := by
      rintro ⟨h1, h2⟩
      exact hx (F9.ext h1 h2)
    have hd : (x.re * x.re + x.im * x.im) * (x.re * x.re + x.im * x.im) = 1 :=
      f9_norm_mul_self x.re x.im hne
    apply F9.ext
    · change x.re * (x.re * (x.re * x.re + x.im * x.im)) -
          x.im * (-x.im * (x.re * x.re + x.im * x.im)) = 1
      calc
        x.re * (x.re * (x.re * x.re + x.im * x.im)) -
            x.im * (-x.im * (x.re * x.re + x.im * x.im))
            = (x.re * x.re + x.im * x.im) * (x.re * x.re + x.im * x.im) := by ring
        _ = 1 := hd
    · change x.re * (-x.im * (x.re * x.re + x.im * x.im)) +
          x.im * (x.re * (x.re * x.re + x.im * x.im)) = 0
      ring
  inv_zero := by
    apply F9.ext
    · change (0 : ZMod 3) * ((0 : ZMod 3) * 0 + 0 * 0) = 0; simp
    · change -(0 : ZMod 3) * ((0 : ZMod 3) * 0 + 0 * 0) = 0; simp
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

/-- Imaginary unit `i = ⟨0, 1⟩ ∈ F9` satisfying `f9I ^ 2 = -1` and `f9I ^ 2 = 2`. -/
def f9I : F9 := ⟨0, 1⟩

/-- Concrete `3`-gate homogeneous degree-2 circuit over `F9` computing `esym F9 6 2` via the
`w = i / 2` degenerate branch of `Lemma 7` (`k = 3`, where `2 * k = 0` in `F9`). -/
noncomputable def lemma7F9K3Circuit : HomogSigmaPiSigma F9 6 2 :=
  lemma7EvenCircuit F9 f9I f9I (f9I * (2 : F9)⁻¹) 3

/-- **Verification of the `2 * k = 0` Degenerate Branch of `Lemma 7` over `F9` at `k = 3`:**
In `F9 = GF(9)`:
1. `(2 : F9) ≠ 0`, `f9I ^ 2 = -1`, and `f9I ^ 2 = 2`,
2. `(2 * (3 : Nat) : F9) = 0` (so dividing by `2 * k` in the generic quadratic formula fails),
3. `w = f9I * (2 : F9)⁻¹` solves `lemma7QuadEq 3 f9I w`, and
4. `lemma7F9K3Circuit` computes `esym F9 6 2` using exactly `3` homogeneous multiplication gates. -/
theorem lemma7_f9_k3_degenerate_branch_witness :
    (2 : F9) ≠ 0 ∧
    f9I ^ 2 = -1 ∧
    f9I ^ 2 = 2 ∧
    (2 * (3 : Nat) : F9) = 0 ∧
    lemma7QuadEq 3 f9I (f9I * (2 : F9)⁻¹) ∧
    lemma7F9K3Circuit.toSigmaPiSigma.toMvPoly = esym F9 6 2 ∧
    lemma7F9K3Circuit.size = 3 := by
  have h2eq : (2 : F9) = ⟨2, 0⟩ := by
    have h11 : (2 : F9) = (1 : F9) + (1 : F9) := one_add_one_eq_two.symm
    rw [h11]
    apply F9.ext
    · change (1 : ZMod 3) + 1 = 2; decide
    · change (0 : ZMod 3) + 0 = 0; decide
  have h3eq : ((3 : Nat) : F9) = 0 := by
    have h3 : ((3 : Nat) : F9) = (2 : F9) + (1 : F9) := by norm_num
    rw [h3, h2eq]
    apply F9.ext
    · change (2 : ZMod 3) + 1 = 0; decide
    · change (0 : ZMod 3) + 0 = 0; decide
  have h2 : (2 : F9) ≠ 0 := by
    rw [h2eq]
    intro h
    have hre := congrArg F9.re h
    exact (by decide : (2 : ZMod 3) ≠ 0) hre
  have hi : f9I ^ 2 = -1 := by
    rw [pow_two]
    apply F9.ext
    · change (0 : ZMod 3) * 0 - 1 * 1 = -(1 : ZMod 3); decide
    · change (0 : ZMod 3) * 1 + 1 * 0 = -(0 : ZMod 3); decide
  have hr2 : f9I ^ 2 = 2 := by
    rw [pow_two, h2eq]
    apply F9.ext
    · change (0 : ZMod 3) * 0 - 1 * 1 = (2 : ZMod 3); decide
    · change (0 : ZMod 3) * 1 + 1 * 0 = (0 : ZMod 3); decide
  have h2k : (2 * (3 : Nat) : F9) = 0 := by
    rw [h3eq, mul_zero]
  have hw : lemma7QuadEq 3 f9I (f9I * (2 : F9)⁻¹) :=
    lemma7QuadEq_of_two_mul_eq_zero h2 3 h2k hi
  have heval : lemma7F9K3Circuit.toSigmaPiSigma.toMvPoly = esym F9 6 2 := by
    unfold lemma7F9K3Circuit
    rw [HomogSigmaPiSigma.toSigmaPiSigma_toMvPoly]
    exact lemma7EvenCircuit_eval F9 h2 f9I f9I (f9I * (2 : F9)⁻¹) hi hr2 hw
  exact ⟨h2, hi, hr2, h2k, hw, heval, lemma7EvenCircuit_size F9 f9I f9I (f9I * (2 : F9)⁻¹) 3⟩

/-- A commutative semiring `F` is square-root-closed if every element `a : F` has a square root
`r : F` with `r ^ 2 = a`. -/
def IsSquareRootClosed (F : Type) [CommSemiring F] : Prop :=
  ∀ a : F, ∃ r : F, r ^ 2 = a

/-- Every algebraically closed field is square-root-closed. -/
theorem isSquareRootClosed_of_isAlgClosed (F : Type) [Field F] [IsAlgClosed F] :
    IsSquareRootClosed F :=
  fun a => IsAlgClosed.exists_pow_nat_eq a zero_lt_two

/-- **`Theorem 5` (Square-Root-Closed Fields of Characteristic `≠ 2`):**
Over any square-root-closed field `F` with `(2 : F) ≠ 0`, `esym F n 2` can be computed by a
homogeneous degree-2 `ΣΠΣ` circuit using `(n + 1) / 2` (`⌈n/2⌉`) multiplication gates. -/
theorem theorem5_squareRootClosed_upper_bound (F : Type) [Field F] (h2 : (2 : F) ≠ 0)
    (hsq : IsSquareRootClosed F) (n : Nat) :
    ∃ C : HomogSigmaPiSigma F n 2,
      C.toSigmaPiSigma.toMvPoly = esym F n 2 ∧ C.size = (n + 1) / 2 := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have hhalf : (2 * k + 1) / 2 = k := by omega
    rw [hhalf]
    exact lemma7_even_upper_bound F h2 k (hsq (-1)) (hsq 2) (Or.inr (hsq ((2 * k : F) - 1)))
  · have hhalf : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    rw [hhalf]
    obtain ⟨i, hi⟩ := hsq (-1)
    exact ⟨lemma6OddCircuit F i k,
      by rw [HomogSigmaPiSigma.toSigmaPiSigma_toMvPoly, lemma6OddCircuit_eval F h2 i hi k],
      lemma6OddCircuit_size F i k⟩

/-- **`Theorem 5` (Algebraically Closed Fields of Characteristic `≠ 2`):**
Over any algebraically closed field `F` with `(2 : F) ≠ 0`, `esym F n 2` is computed by a
homogeneous degree-2 `ΣΠΣ` circuit of size `(n + 1) / 2`. -/
theorem theorem5_isAlgClosed_upper_bound (F : Type) [Field F] [IsAlgClosed F]
    (h2 : (2 : F) ≠ 0) (n : Nat) :
    ∃ C : HomogSigmaPiSigma F n 2,
      C.toSigmaPiSigma.toMvPoly = esym F n 2 ∧ C.size = (n + 1) / 2 :=
  theorem5_squareRootClosed_upper_bound F h2 (isSquareRootClosed_of_isAlgClosed F) n

/-- **`Theorem 5` (Complex Numbers `ℂ` — Radhakrishnan–Sen–Vishwanathan, FSTTCS 2000):**
For every `n : ℕ`, `esym ℂ n 2` can be computed over `ℂ` by a homogeneous degree-2 `ΣΠΣ` circuit
using `(n + 1) / 2` (`⌈n/2⌉`) multiplication gates. -/
theorem theorem5_complex_upper_bound (n : Nat) :
    ∃ C : HomogSigmaPiSigma ℂ n 2,
      C.toSigmaPiSigma.toMvPoly = esym ℂ n 2 ∧ C.size = (n + 1) / 2 := by
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  have hi : ∃ i : ℂ, i ^ 2 = -1 := ⟨Complex.I, Complex.I_sq⟩
  have hsqrtNat : ∀ m : Nat, ∃ r : ℂ, r ^ 2 = (m : ℂ) := by
    intro m
    refine ⟨((Real.sqrt m : ℝ) : ℂ), ?_⟩
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg m), Complex.ofReal_natCast]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have hhalf : (2 * k + 1) / 2 = k := by omega
    rw [hhalf]
    cases k with
    | zero =>
        exact lemma7_even_upper_bound ℂ h2 0 hi (hsqrtNat 2) (Or.inl (by simp))
    | succ m =>
        obtain ⟨s, hs⟩ := hsqrtNat (2 * (m + 1) - 1)
        have hs' : s ^ 2 = (2 * (m + 1 : Nat) : ℂ) - 1 := by
          rw [hs]
          have hle : 1 ≤ 2 * (m + 1) := by omega
          rw [Nat.cast_sub hle]
          push_cast
          ring
        exact lemma7_even_upper_bound ℂ h2 (m + 1) hi (hsqrtNat 2) (Or.inr ⟨s, hs'⟩)
  · have hhalf : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    rw [hhalf]
    exact ⟨lemma6OddCircuit ℂ Complex.I k,
      by rw [HomogSigmaPiSigma.toSigmaPiSigma_toMvPoly,
        lemma6OddCircuit_eval ℂ h2 Complex.I Complex.I_sq k],
      lemma6OddCircuit_size ℂ Complex.I k⟩

/-! ## Section 2: Isotropic Dimension Bounds, Determinants, and `Lemmas 10–13` -/

/-- Even-dimension isotropic bound: for `n = 2 * k` over ANY field `F`, every `IsSym2Isotropic`
subspace `W ≤ (Fin (2 * k) → F)` has `Module.finrank F W ≤ k`. -/
theorem finrank_le_half_even_of_sym2Isotropic {F : Type} [Field F] {k : Nat}
    {W : Submodule F (Fin (2 * k) → F)} (hW : IsSym2Isotropic W) :
    Module.finrank F W ≤ k := by
  have h := two_mul_finrank_le_succ_of_sym2Isotropic hW
  omega

/-- Odd-dimension isotropic bound: for `n = 2 * k + 1` over ANY field `F` with `(2 * k : F) ≠ 0`,
every `IsSym2Isotropic` subspace `W ≤ (Fin (2 * k + 1) → F)` has `Module.finrank F W ≤ k`. -/
theorem finrank_le_half_odd_of_sym2Isotropic {F : Type} [Field F] {k : Nat}
    (h2k : (2 * k : F) ≠ 0) {W : Submodule F (Fin (2 * k + 1) → F)} (hW : IsSym2Isotropic W) :
    Module.finrank F W ≤ k := by
  by_contra hgt
  have hge : k + 1 ≤ Module.finrank F W := by omega
  let W₀ : Submodule F (Fin (2 * k + 1) → F) := W ⊓ LinearMap.ker (coordSumLin F (2 * k + 1))
  have hWle : W ≤ dotOrth W₀ := sym2Isotropic_le_dotOrth_ker hW
  have hdim_le : Module.finrank F W ≤ Module.finrank F (dotOrth W₀) :=
    Submodule.finrank_mono hWle
  have hcodim : Module.finrank F W ≤ Module.finrank F W₀ + 1 :=
    finrank_le_finrank_inf_ker_add_one W (coordSumLin F (2 * k + 1))
  have horth : Module.finrank F W₀ + Module.finrank F (dotOrth W₀) = 2 * k + 1 :=
    finrank_add_finrank_dotOrth W₀
  have hW0eq : Module.finrank F W₀ = k := by omega
  have hWeq : Module.finrank F W = k + 1 := by omega
  have hOeq : Module.finrank F (dotOrth W₀) = k + 1 := by omega
  have hW_eq_orth : W = dotOrth W₀ :=
    Submodule.eq_of_le_of_finrank_eq hWle (hWeq.trans hOeq.symm)
  have hones_mem : allOnesVec F (2 * k + 1) ∈ W := by
    rw [hW_eq_orth, mem_dotOrth]
    intro u hu
    have hs : coordSum u = 0 := hu.2
    have hdot : dotProd u (allOnesVec F (2 * k + 1)) = coordSum u := by
      simp [dotProd, allOnesVec, coordSum]
    rw [hdot, hs]
  have hW0_ne_W : W₀ ≠ W := by
    intro heq
    have hfr := congrArg (fun S : Submodule F (Fin (2 * k + 1) → F) => Module.finrank F S) heq
    omega
  have hex : ∃ v ∈ W, coordSum v ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply hW0_ne_W
    apply le_antisymm inf_le_left
    intro v hv
    exact ⟨hv, hnone v hv⟩
  obtain ⟨v, hvW, hvs⟩ := hex
  have hB : sym2Bilin (allOnesVec F (2 * k + 1)) v = 0 := hW.2 _ hones_mem v hvW
  have hs1 : coordSum (allOnesVec F (2 * k + 1)) = (2 * k + 1 : F) := by
    simp [coordSum, allOnesVec]
  have hd1 : dotProd (allOnesVec F (2 * k + 1)) v = coordSum v := by
    simp [dotProd, allOnesVec, coordSum]
  unfold sym2Bilin at hB
  rw [hs1, hd1] at hB
  have hprod : (2 * k : F) * coordSum v = 0 := by
    calc
      (2 * k : F) * coordSum v = (2 * k + 1 : F) * coordSum v - coordSum v := by ring
      _ = 0 := hB
  exact h2k ((mul_eq_zero.mp hprod).resolve_right hvs)

/-- Unified rank-1 perturbation determinant identity over every commutative ring `F`:
for `1 ≤ m`, `det (a • I_m + b • J_m) = a ^ (m - 1) * (a + m * b)`. -/
theorem det_diag_add_allOnes {F : Type} [CommRing F] (a b : F) :
    ∀ {m : Nat}, 1 ≤ m →
      (a • (1 : Matrix (Fin m) (Fin m) F) + b • allOnesMat F m).det =
        a ^ (m - 1) * (a + (m : F) * b)
  | 0, hm => absurd hm (by omega)
  | n + 1, _ => by
      let M : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
        a • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) + b • allOnesMat F (n + 1)
      let U : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
        Matrix.of fun i j => if i = j then 1 else if j = 0 then -1 else 0
      let V : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
        Matrix.of fun i j => if i = j then 1 else if j = 0 then 1 else 0
      have hU_lt : U.BlockTriangular OrderDual.toDual := by
        intro i j hij
        have hlt : i < j := hij
        have hne : i ≠ j := ne_of_lt hlt
        have hj0 : j ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le i) hlt)
        simp [U, hne, hj0]
      have hV_lt : V.BlockTriangular OrderDual.toDual := by
        intro i j hij
        have hlt : i < j := hij
        have hne : i ≠ j := ne_of_lt hlt
        have hj0 : j ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le i) hlt)
        simp [V, hne, hj0]
      have hU_det : U.det = 1 := by
        rw [Matrix.det_of_isLowerTriangular U hU_lt]
        exact Finset.prod_eq_one fun i _ => by simp [U]
      have hV_det : V.det = 1 := by
        rw [Matrix.det_of_isLowerTriangular V hV_lt]
        exact Finset.prod_eq_one fun i _ => by simp [V]
      have hUM : ∀ i j : Fin (n + 1),
          (U * M) i j =
            if i = 0 then (if j = 0 then a + b else b)
            else if j = 0 then -a else if i = j then a else 0 := by
        intro i j
        rw [Matrix.mul_apply]
        by_cases hi : i = 0
        · subst hi
          rw [Finset.sum_eq_single (0 : Fin (n + 1))]
          · simp only [U, M, Matrix.of_apply, ↓reduceIte, one_mul, Matrix.add_apply,
              Matrix.smul_apply, Matrix.one_apply, allOnesMat, smul_eq_mul, mul_one]
            by_cases hj : j = 0
            · subst hj; simp
            · have h0j : (0 : Fin (n + 1)) ≠ j := Ne.symm hj
              simp [hj, h0j]
          · intro k _ hk0
            have h0k : (0 : Fin (n + 1)) ≠ k := Ne.symm hk0
            simp [U, h0k, hk0]
          · intro h; exact absurd (Finset.mem_univ _) h
        · have hsum :
              (∑ k : Fin (n + 1), U i k * M k j) = U i 0 * M 0 j + U i i * M i j := by
            have hpair :
                (∑ k ∈ ({0, i} : Finset (Fin (n + 1))), U i k * M k j) =
                  U i 0 * M 0 j + U i i * M i j :=
              Finset.sum_pair (Ne.symm hi)
            rw [← hpair]
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            have hik : i ≠ k := Ne.symm hk.2
            simp [U, hik, hk.1]
          rw [hsum]
          simp only [U, M, Matrix.of_apply, hi, ↓reduceIte, Matrix.add_apply, Matrix.smul_apply,
            Matrix.one_apply, allOnesMat, smul_eq_mul, mul_one]
          by_cases hj : j = 0
          · subst hj
            simp [hi]
          · have h0j : (0 : Fin (n + 1)) ≠ j := Ne.symm hj
            by_cases hij : i = j
            · subst hij; simp [hj, h0j]
            · simp [hj, h0j, hij]
      have hUMV : ∀ i j : Fin (n + 1),
          (U * M * V) i j =
            if i = 0 then (if j = 0 then a + ((n + 1 : Nat) : F) * b else b)
            else if i = j then a else 0 := by
        intro i j
        rw [Matrix.mul_apply]
        by_cases hj : j = 0
        · subst hj
          have hcol : ∀ k : Fin (n + 1), V k 0 = 1 := by
            intro k; by_cases hk : k = 0 <;> simp [V, hk]
          simp_rw [hcol, mul_one, hUM i]
          by_cases hi : i = 0
          · subst hi
            simp only [↓reduceIte]
            rw [Fin.sum_univ_succ]
            simp only [↓reduceIte, Fin.succ_ne_zero, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
            ring
          · simp only [hi, ↓reduceIte]
            rw [Fin.sum_univ_succ]
            simp only [↓reduceIte, Fin.succ_ne_zero]
            have htail : (∑ k : Fin n, if i = k.succ then a else 0) = a := by
              obtain ⟨p, hp⟩ := Fin.eq_succ_of_ne_zero hi
              rw [Finset.sum_eq_single p]
              · simp [hp]
              · intro k _ hkp
                have hne : i ≠ k.succ := by rw [hp]; intro h; exact hkp (Fin.succ_injective _ h).symm
                simp [hne]
              · intro h; exact absurd (Finset.mem_univ p) h
            rw [htail, neg_add_cancel]
        · rw [Finset.sum_eq_single j]
          · simp only [V, Matrix.of_apply, ↓reduceIte, mul_one, hUM i j, hj]
          · intro k _ hkj
            simp [V, hkj, hj]
          · intro h; exact absurd (Finset.mem_univ j) h
      have hUMV_ut : (U * M * V).BlockTriangular id := by
        intro i j hij
        have hlt : j < i := hij
        have hi0 : i ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le j) hlt)
        have hne : i ≠ j := ne_of_gt hlt
        rw [hUMV i j]
        simp [hi0, hne]
      have hdet_eq : (U * M * V).det = M.det := by
        rw [Matrix.det_mul, Matrix.det_mul, hU_det, hV_det, one_mul, mul_one]
      rw [← hdet_eq, Matrix.det_of_isUpperTriangular hUMV_ut]
      rw [Fin.prod_univ_succ]
      have h00 : (U * M * V) 0 0 = a + ((n + 1 : Nat) : F) * b := by
        rw [hUMV 0 0]; simp
      have hdiag_rest : ∀ k : Fin n, (U * M * V) k.succ k.succ = a := by
        intro k; rw [hUMV k.succ k.succ]; simp [Fin.succ_ne_zero]
      rw [h00]
      simp_rw [hdiag_rest, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      simp [mul_comm]

/-- Determinant of `J_m - I_m` (used in `Lemmas 10` and `13`):
for `1 ≤ m`, `(allOnesMat F m - 1).det = (-1 : F) ^ (m - 1) * ((m : F) - 1)`. -/
theorem det_allOnes_sub_one {F : Type} [CommRing F] {m : Nat} (hm : 1 ≤ m) :
    (allOnesMat F m - (1 : Matrix (Fin m) (Fin m) F)).det =
      (-1 : F) ^ (m - 1) * ((m : F) - 1) := by
  have heq : allOnesMat F m - (1 : Matrix (Fin m) (Fin m) F) =
      (-1 : F) • (1 : Matrix (Fin m) (Fin m) F) + (1 : F) • allOnesMat F m := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      allOnesMat, smul_eq_mul]
    split_ifs <;> ring
  rw [heq, det_diag_add_allOnes (-1 : F) (1 : F) hm]
  ring

/-- Determinant of `I_m + J_m` (used in `Lemma 11`):
for every `m : ℕ`, `(1 + allOnesMat F m).det = (m : F) + 1`. -/
theorem det_one_add_allOnes {F : Type} [CommRing F] (m : Nat) :
    ((1 : Matrix (Fin m) (Fin m) F) + allOnesMat F m).det = (m : F) + 1 := by
  cases m with
  | zero => simp
  | succ n =>
      have heq : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) + allOnesMat F (n + 1) =
          (1 : F) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) + (1 : F) • allOnesMat F (n + 1) := by
        simp
      rw [heq, det_diag_add_allOnes (1 : F) (1 : F) (by omega)]
      simp [add_comm]

/-- **Partial-Derivative Dimension of `esym F (k + 1) 2` (`Lemma 10` Bridge):**
When `(k : F) ≠ 0`, the first-order partial derivatives of `esym F (k + 1) 2` are linearly
independent (via `det (J_{k+1} - I_{k+1}) = (-1)^k * k ≠ 0`), giving
`pdDimEq F 1 (esym F (k + 1) 2) = k + 1` in `Depth3HomogeneousCircuitAndPDCore`. -/
theorem esym2_pderiv_dim_eq {F : Type} [Field F] {k : Nat} (hk : (k : F) ≠ 0) :
    pdDimEq F 1 (esym F (k + 1) 2) = k + 1 := by
  have hpd_formula : ∀ i : Fin (k + 1),
      MvPolynomial.pderiv i (esym F (k + 1) 2) =
        ∑ j : Fin (k + 1), if j = i then 0 else (MvPolynomial.X j : MvPolynomial (Fin (k + 1)) F) := by
    intro i
    rw [esym_two_eq_sum_lt, map_sum]
    have hinner : ∀ a : Fin (k + 1),
        MvPolynomial.pderiv i
          (∑ b : Fin (k + 1), if a < b then
            (MvPolynomial.X a : MvPolynomial (Fin (k + 1)) F) * MvPolynomial.X b else 0) =
        ∑ b : Fin (k + 1),
          ((if a < b ∧ a = i then (MvPolynomial.X b : MvPolynomial (Fin (k + 1)) F) else 0) +
           (if a < b ∧ b = i then (MvPolynomial.X a : MvPolynomial (Fin (k + 1)) F) else 0)) := by
      intro a
      rw [map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hab : a < b
      · simp only [hab, true_and, ↓reduceIte, Derivation.leibniz, MvPolynomial.pderiv_X,
          smul_eq_mul, Pi.single_apply]
        by_cases ha : a = i
        · subst ha
          have hbi : b ≠ a := ne_of_gt hab
          simp [hbi]
        · by_cases hb : b = i
          · subst hb; simp [ha]
          · simp [ha, hb]
      · simp [hab]
    simp_rw [hinner, Finset.sum_add_distrib]
    have h1 :
        (∑ a : Fin (k + 1), ∑ b : Fin (k + 1),
          if a < b ∧ a = i then (MvPolynomial.X b : MvPolynomial (Fin (k + 1)) F) else 0) =
        ∑ j : Fin (k + 1), if i < j then (MvPolynomial.X j : MvPolynomial (Fin (k + 1)) F) else 0 := by
      rw [Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun j _ => by simp
      · intro a _ hai
        refine Finset.sum_eq_zero fun b _ => by simp [hai]
      · intro h; exact absurd (Finset.mem_univ i) h
    have h2 :
        (∑ a : Fin (k + 1), ∑ b : Fin (k + 1),
          if a < b ∧ b = i then (MvPolynomial.X a : MvPolynomial (Fin (k + 1)) F) else 0) =
        ∑ j : Fin (k + 1), if j < i then (MvPolynomial.X j : MvPolynomial (Fin (k + 1)) F) else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hbi; simp [hbi]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy j i with hlt | rfl | hgt
    · have hne : j ≠ i := ne_of_lt hlt
      have hnot : ¬ i < j := not_lt.mpr (le_of_lt hlt)
      simp [hlt, hne, hnot]
    · simp
    · have hne : j ≠ i := ne_of_gt hgt
      have hnot : ¬ j < i := not_lt.mpr (le_of_lt hgt)
      simp [hgt, hne, hnot]
  have hle : pdDimEq F 1 (esym F (k + 1) 2) ≤ k + 1 := by
    unfold pdDimEq pdSpaceEq
    let f : Fin (k + 1) → MvPolynomial (Fin (k + 1)) F :=
      fun i => tuplePDeriv (fun _ : Fin 1 => i) (esym F (k + 1) 2)
    have hrange :
        Set.range (fun w : Fin 1 → Fin (k + 1) => tuplePDeriv w (esym F (k + 1) 2)) ⊆
          Set.range f := by
      rintro p ⟨w, rfl⟩
      refine ⟨w 0, ?_⟩
      dsimp only [f]
      congr 1
      funext s
      fin_cases s
      rfl
    have : Module.Finite F (Submodule.span F (Set.range f)) :=
      Module.Finite.span_of_finite F (Set.finite_range f)
    have hmono : Module.finrank F
        (Submodule.span F (Set.range fun w : Fin 1 → Fin (k + 1) =>
          tuplePDeriv w (esym F (k + 1) 2))) ≤
        Module.finrank F (Submodule.span F (Set.range f)) :=
      Submodule.finrank_mono (Submodule.span_mono hrange)
    have hcard : Module.finrank F (Submodule.span F (Set.range f)) ≤ k + 1 := by
      classical
      have hspan : Submodule.span F (Set.range f) =
          Submodule.span F ((Finset.univ.image f : Finset _) : Set (MvPolynomial (Fin (k + 1)) F)) := by
        simp
      rw [hspan]
      exact (finrank_span_finset_le_card (Finset.univ.image f)).trans
        (Finset.card_image_le.trans (by simp))
    exact hmono.trans hcard
  have hge : k + 1 ≤ pdDimEq F 1 (esym F (k + 1) 2) := by
    suffices h : Fintype.card (Fin (k + 1)) ≤ pdDimEq F 1 (esym F (k + 1) 2) by
      simpa using h
    refine pdDimEq_ge_of_linearIndependent (F := F) (k := 1) (f := esym F (k + 1) 2)
      (fun i : Fin (k + 1) => tuplePDeriv (fun _ : Fin 1 => i) (esym F (k + 1) 2))
      (fun i => Submodule.subset_span ⟨fun _ => i, rfl⟩) ?_
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hcoeff : ∀ j : Fin (k + 1),
        ((allOnesMat F (k + 1) - (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) F)).mulVec c) j = 0 := by
      intro j
      have hcj := congrArg (fun p : MvPolynomial (Fin (k + 1)) F => p.coeff (Finsupp.single j 1)) hc
      rw [MvPolynomial.coeff_sum] at hcj
      have hzero : (0 : MvPolynomial (Fin (k + 1)) F).coeff (Finsupp.single j 1) = 0 := by
        simp [AddMonoidAlgebra.coeff_zero]
      rw [hzero] at hcj
      have hterm : ∀ i : Fin (k + 1),
          (c i • tuplePDeriv (fun _ : Fin 1 => i) (esym F (k + 1) 2)).coeff (Finsupp.single j 1) =
            (allOnesMat F (k + 1) - (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) F)) j i * c i := by
        intro i
        have htp : tuplePDeriv (fun _ : Fin 1 => i) (esym F (k + 1) 2) =
            MvPolynomial.pderiv i (esym F (k + 1) 2) := by
          simp [tuplePDeriv]
        rw [htp, hpd_formula i, MvPolynomial.smul_eq_C_mul, MvPolynomial.coeff_C_mul,
          MvPolynomial.coeff_sum]
        have hsum_j :
            (∑ a : Fin (k + 1), (if a = i then (0 : MvPolynomial (Fin (k + 1)) F)
              else MvPolynomial.X a).coeff (Finsupp.single j 1)) =
            if j = i then 0 else 1 := by
          rw [Finset.sum_eq_single j]
          · by_cases hji : j = i
            · simp [hji, AddMonoidAlgebra.coeff_zero]
            · simp [hji, MvPolynomial.X, MvPolynomial.coeff_monomial]
          · intro a _ haj
            by_cases hai : a = i
            · simp [hai, AddMonoidAlgebra.coeff_zero]
            · simp only [hai, ↓reduceIte, MvPolynomial.X, MvPolynomial.coeff_monomial]
              have hne : Finsupp.single a 1 ≠ Finsupp.single j 1 := by
                intro h
                have hv := congrArg (fun f : Fin (k + 1) →₀ Nat => f a) h
                simp only [Finsupp.single_apply, ↓reduceIte, haj.symm] at hv
                omega
              simp [hne]
          · intro h; exact absurd (Finset.mem_univ j) h
        rw [hsum_j]
        simp only [Matrix.sub_apply, allOnesMat, Matrix.one_apply]
        split_ifs <;> ring
      simp_rw [hterm] at hcj
      exact hcj
    let M := allOnesMat F (k + 1) - (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) F)
    have hdet : M.det ≠ 0 := by
      dsimp only [M]
      rw [det_allOnes_sub_one (by omega)]
      have hcast : (((k + 1 : Nat) : F) - 1) = (k : F) := by push_cast; ring
      rw [hcast]
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hk
    have hMc : M.mulVec c = 0 := funext hcoeff
    have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
    have hc0 : c = 0 := by
      have h1 := congrArg (M⁻¹.mulVec) hMc
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hunit, Matrix.one_mulVec,
        Matrix.mulVec_zero] at h1
      exact h1
    intro i
    exact congrFun hc0 i
  exact le_antisymm hle hge

/-- Linear independence of the `m` columns of any block substitution matrix
`blockSubstMat hmr L : Matrix (Fin n) (Fin m) F`, giving `m ≤ finrank F (colSpan)`. -/
theorem le_finrank_span_cols_blockSubstMat {F : Type} [Field F] {n m r : Nat}
    (hmr : m + r = n) (L : Matrix (Fin r) (Fin m) F) :
    m ≤ Module.finrank F (Submodule.span F (Set.range (matCol (blockSubstMat hmr L)))) := by
  have hli : LinearIndependent F (matCol (blockSubstMat hmr L)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hj := congrFun hc ⟨j.val, by omega⟩
    have htop : ∀ a : Fin m, matCol (blockSubstMat hmr L) a ⟨j.val, by omega⟩ =
        if j = a then 1 else 0 := by
      intro a
      change blockSubstMat hmr L ⟨j.val, by omega⟩ a = _
      unfold blockSubstMat
      simp only [j.isLt, ↓reduceDIte]
      by_cases h : j = a
      · subst h; simp
      · have hne : j.val ≠ a.val := fun hv => h (Fin.ext hv)
        simp [h, hne]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
    simp_rw [htop] at hj
    simpa using hj
  have hcard : Module.finrank F (Submodule.span F (Set.range (matCol (blockSubstMat hmr L)))) = m := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  omega

/-- Strong characteristic-free even block-substitution non-vanishing: over ANY field `F` and for
any `1 ≤ k`, `S^2_{2k}(X_1, ..., X_{k+1}, ℓ_1, ..., ℓ_{k-1}) ≠ 0`. -/
theorem even_subst_ne_zero {F : Type} [Field F] {k : Nat} (hk : 1 ≤ k)
    (L : Matrix (Fin (k - 1)) (Fin (k + 1)) F) :
    esym2SubstBlock (n := 2 * k) (by omega) L ≠ 0 := by
  intro h0
  have hiso := isSym2Isotropic_span_cols_of_subst_zero _ h0
  have hge := le_finrank_span_cols_blockSubstMat (n := 2 * k) (by omega) L
  have hle := finrank_le_half_even_of_sym2Isotropic hiso
  omega

/-- **`Lemma 10`:** When `(k : F) ≠ 0` (`1 ≤ k`),
`S^2_{2k}(X_1, ..., X_{k+1}, ℓ_1, ..., ℓ_{k-1}) ≠ 0`. -/
theorem lemma10_even_subst_ne_zero {F : Type} [Field F] {k : Nat} (hk : 1 ≤ k)
    (_hkne : (k : F) ≠ 0) (L : Matrix (Fin (k - 1)) (Fin (k + 1)) F) :
    esym2SubstBlock (n := 2 * k) (by omega) L ≠ 0 :=
  even_subst_ne_zero hk L

/-- **`Lemma 11`:** When `(2 : F) ≠ 0` and `(k : F) ≠ -1` (`1 ≤ k`),
`S^2_{2k}(X_1, ..., X_{k+1}, ℓ_1, ..., ℓ_{k-1}) ≠ 0`. -/
theorem lemma11_even_subst_ne_zero {F : Type} [Field F] {k : Nat} (hk : 1 ≤ k)
    (_h2 : (2 : F) ≠ 0) (_hkne : (k : F) ≠ -1) (L : Matrix (Fin (k - 1)) (Fin (k + 1)) F) :
    esym2SubstBlock (n := 2 * k) (by omega) L ≠ 0 :=
  even_subst_ne_zero hk L

/-- **`Lemma 12`:** Over any field `F` with `(2 : F) ≠ 0` (`1 ≤ k`),
`S^2_{2k}(X_1, ..., X_{k+1}, ℓ_1, ..., ℓ_{k-1}) ≠ 0`. -/
theorem lemma12_even_subst_ne_zero {F : Type} [Field F] {k : Nat} (hk : 1 ≤ k)
    (_h2 : (2 : F) ≠ 0) (L : Matrix (Fin (k - 1)) (Fin (k + 1)) F) :
    esym2SubstBlock (n := 2 * k) (by omega) L ≠ 0 :=
  even_subst_ne_zero hk L

/-- **`Lemma 13` (Sharpened Guard `(2 * k : F) ≠ 0`):**
Over any field `F` with `(2 * k : F) ≠ 0` (strictly weakening the printed `k ≠ 0, ±1` and
`char ≠ 2` hypothesis), `S^2_{2k+1}(X_1, ..., X_{k+1}, ℓ_1, ..., ℓ_k) ≠ 0`. -/
theorem lemma13_odd_subst_ne_zero {F : Type} [Field F] {k : Nat} (h2k : (2 * k : F) ≠ 0)
    (L : Matrix (Fin k) (Fin (k + 1)) F) :
    esym2SubstBlock (n := 2 * k + 1) (by omega) L ≠ 0 := by
  intro h0
  have hiso := isSym2Isotropic_span_cols_of_subst_zero _ h0
  have hge := le_finrank_span_cols_blockSubstMat (n := 2 * k + 1) (by omega) L
  have hle := finrank_le_half_odd_of_sym2Isotropic h2k hiso
  omega

/-- Corollary matching the original printed guard of `Lemma 13` (`(2 : F) ≠ 0`, `k ≠ 0, ±1`). -/
theorem lemma13_odd_subst_ne_zero_paper_guard {F : Type} [Field F] {k : Nat}
    (h2 : (2 : F) ≠ 0) (hk0 : (k : F) ≠ 0) (_hk1 : (k : F) ≠ 1) (_hkm1 : (k : F) ≠ -1)
    (L : Matrix (Fin k) (Fin (k + 1)) F) :
    esym2SubstBlock (n := 2 * k + 1) (by omega) L ≠ 0 :=
  lemma13_odd_subst_ne_zero (mul_ne_zero h2 hk0) L

/-! ## Section 3: `Theorem 7`, Negative Controls, Sharpness Witness, & `ℂ` vs `ℝ` Separation -/

/-- **`Theorem 7` (General Characteristic-`≠ 2` Lower Bound, Strictly Guarded by `2 ≤ n`):**
Over any field `F` with `(2 : F) ≠ 0`, if `2 ≤ n` and either `n` is even or
`(2 * (n / 2) : F) ≠ 0`, then every unrestricted `SigmaPiSigma F n` circuit computing
`esym F n 2` requires at least `(n + 1) / 2` (`⌈n/2⌉`) multiplication gates. -/
theorem theorem7_charNe2_lower_bound {F : Type} [Field F] (_h2 : (2 : F) ≠ 0) {n : Nat}
    (hn : 2 ≤ n) (hparity : Even n ∨ ((2 * (n / 2) : Nat) : F) ≠ 0)
    (C : SigmaPiSigma F n) (hC : C.toMvPoly = esym F n 2) :
    (n + 1) / 2 ≤ C.size := by
  obtain ⟨W, hdim, hWiso⟩ := exists_sym2Isotropic_of_sigmaPiSigma C hC
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have hle : Module.finrank F W ≤ k := finrank_le_half_even_of_sym2Isotropic hWiso
    omega
  · have h2k : (2 * k : F) ≠ 0 := by
      rcases hparity with heven | hne
      · exfalso
        rcases heven with ⟨m, hm⟩
        omega
      · have hdiv : (2 * k + 1) / 2 = k := by omega
        rw [hdiv] at hne
        simpa [Nat.cast_mul, Nat.cast_ofNat] using hne
    have hle : Module.finrank F W ≤ k := finrank_le_half_odd_of_sym2Isotropic h2k hWiso
    omega

/-- **`Theorem 7` (All Characteristic-Zero Fields, Strictly Guarded by `2 ≤ n`):**
Over every characteristic-zero field `F` and for every `2 ≤ n`, any unrestricted `SigmaPiSigma F n`
circuit computing `esym F n 2` has `(n + 1) / 2 ≤ C.size`. -/
theorem theorem7_charZero_lower_bound {F : Type} [Field F] [CharZero F] {n : Nat} (hn : 2 ≤ n)
    (C : SigmaPiSigma F n) (hC : C.toMvPoly = esym F n 2) :
    (n + 1) / 2 ≤ C.size := by
  have h2 : (2 : F) ≠ 0 := by norm_num
  have h2half : ((2 * (n / 2) : Nat) : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact theorem7_charNe2_lower_bound h2 hn (Or.inr h2half) C hC

/-- **`Theorem 7` (Complex Numbers `ℂ`, Strictly Guarded by `2 ≤ n`):**
For every `2 ≤ n`, any unrestricted `SigmaPiSigma ℂ n` circuit computing `esym ℂ n 2` requires at
least `(n + 1) / 2` (`⌈n/2⌉`) multiplication gates. -/
theorem theorem7_complex_lower_bound {n : Nat} (hn : 2 ≤ n)
    (C : SigmaPiSigma ℂ n) (hC : C.toMvPoly = esym ℂ n 2) :
    (n + 1) / 2 ≤ C.size :=
  theorem7_charZero_lower_bound hn C hC

/-- **`Theorem 7` Negative Control at `n = 1` (`theorem7_n1_negative_control`):**
Over every commutative semiring `F`, `esym F 1 2 = 0` is computed by the empty `0`-gate circuit
`⟨[]⟩ : SigmaPiSigma F 1` with `size = 0 < 1 = (1 + 1) / 2`, proving that the `2 ≤ n` guard on
`Theorem 7` is strictly necessary. -/
theorem theorem7_n1_negative_control (F : Type) [CommSemiring F] :
    esym F 1 2 = 0 ∧
    (⟨[]⟩ : SigmaPiSigma F 1).toMvPoly = esym F 1 2 ∧
    (⟨[]⟩ : SigmaPiSigma F 1).size < (1 + 1) / 2 := by
  have hes : esym F 1 2 = 0 := by
    rw [esym_two_eq_sum_lt]
    simp
  refine ⟨hes, ?_, by simp [Depth3SPS.size]⟩
  simp [Depth3SPS.toMvPoly, hes]

/-- Concrete specialization of the `n = 1` negative control to `ℂ`. -/
theorem theorem7_n1_complex_negative_control :
    esym ℂ 1 2 = 0 ∧
    (⟨[]⟩ : SigmaPiSigma ℂ 1).toMvPoly = esym ℂ 1 2 ∧
    (⟨[]⟩ : SigmaPiSigma ℂ 1).size < (1 + 1) / 2 :=
  theorem7_n1_negative_control ℂ

/-- Explicit `6 × 11` generator matrix over `ZMod 5` witnessing a `6`-dimensional
`IsSym2Isotropic` subspace of `(ZMod 5)^11` (`n = 11 = 2 * 5 + 1`, where `(2 * 5 : ZMod 5) = 0`),
demonstrating sharpness of the `(2 * k : F) ≠ 0` guard in `finrank_le_half_odd_of_sym2Isotropic`
and `Lemma 13`. -/
def zmod5N11WitnessMat : Matrix (Fin 11) (Fin 6) (ZMod 5) :=
  fun i a =>
    match a, i with
    | 0, _ => 1
    | 1, 0 => 1 | 1, 1 => 4 | 1, 2 => 2 | 1, 3 => 3 | 1, _ => 0
    | 2, 4 => 1 | 2, 5 => 4 | 2, 6 => 2 | 2, 7 => 3 | 2, _ => 0
    | 3, 0 => 1 | 3, 1 => 1 | 3, 2 => 4 | 3, 3 => 4
    | 3, 4 => 2 | 3, 5 => 2 | 3, 6 => 3 | 3, 7 => 3 | 3, _ => 0
    | 4, 0 => 1 | 4, 1 => 1 | 4, 2 => 1 | 4, 3 => 1
    | 4, 4 => 4 | 4, 5 => 4 | 4, 6 => 4 | 4, 7 => 4
    | 4, 8 => 1 | 4, 9 => 4 | 4, 10 => 0
    | 5, 10 => 0 | 5, _ => 1

private theorem zmod5_five_eq_zero : (5 : ZMod 5) = 0 := by decide
private theorem zmod5_two_ne_zero : (2 : ZMod 5) ≠ 0 := by decide

/-- **Sharpness Witness for the `(2 * k : F) ≠ 0` Guard (`zmod5_n11_isotropic_dim6_witness`):**
At `n = 11 = 2 * 5 + 1` over `ZMod 5`, `(2 * 5 : ZMod 5) = 0`, and the column span of
`zmod5N11WitnessMat` is an `IsSym2Isotropic` subspace of `Fin 11 → ZMod 5` of exact dimension
`6 = k + 1 > k`. -/
theorem zmod5_n11_isotropic_dim6_witness :
    (2 * (5 : Nat) : ZMod 5) = 0 ∧
    ∃ W : Submodule (ZMod 5) (Fin 11 → ZMod 5),
      IsSym2Isotropic W ∧ Module.finrank (ZMod 5) W = 6 := by
  have h2k : (2 * (5 : Nat) : ZMod 5) = 0 := by decide
  have hQ : ∀ a : Fin 6, sym2Quad (matCol zmod5N11WitnessMat a) = 0 := by
    decide
  have hB : ∀ a b : Fin 6, a < b →
      sym2Bilin (matCol zmod5N11WitnessMat a) (matCol zmod5N11WitnessMat b) = 0 := by
    decide
  have h0 : esym2SubstHom zmod5N11WitnessMat = 0 :=
    (esym2SubstHom_eq_zero_iff zmod5N11WitnessMat).mpr ⟨hQ, hB⟩
  have hiso := isSym2Isotropic_span_cols_of_subst_zero zmod5N11WitnessMat h0
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hli : LinearIndependent (ZMod 5) (matCol zmod5N11WitnessMat) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hrow : ∀ i : Fin 11,
        c 0 * zmod5N11WitnessMat i 0 + c 1 * zmod5N11WitnessMat i 1 +
        c 2 * zmod5N11WitnessMat i 2 + c 3 * zmod5N11WitnessMat i 3 +
        c 4 * zmod5N11WitnessMat i 4 + c 5 * zmod5N11WitnessMat i 5 = 0 := by
      intro i
      have hi := congrFun hc i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Fin.sum_univ_six, matCol] at hi
      exact hi
    have h10 : c 0 * 1 + c 1 * 0 + c 2 * 0 + c 3 * 0 + c 4 * 0 + c 5 * 0 = 0 := hrow 10
    have h8 : c 0 * 1 + c 1 * 0 + c 2 * 0 + c 3 * 0 + c 4 * 1 + c 5 * 1 = 0 := hrow 8
    have h9 : c 0 * 1 + c 1 * 0 + c 2 * 0 + c 3 * 0 + c 4 * 4 + c 5 * 1 = 0 := hrow 9
    have h4 : c 0 * 1 + c 1 * 0 + c 2 * 1 + c 3 * 2 + c 4 * 4 + c 5 * 1 = 0 := hrow 4
    have h5 : c 0 * 1 + c 1 * 0 + c 2 * 4 + c 3 * 2 + c 4 * 4 + c 5 * 1 = 0 := hrow 5
    have h0' : c 0 * 1 + c 1 * 1 + c 2 * 0 + c 3 * 1 + c 4 * 1 + c 5 * 1 = 0 := hrow 0
    have hc0 : c 0 = 0 := by
      simpa only [mul_one, mul_zero, add_zero] using h10
    have h8' : c 4 + c 5 = 0 := by
      simpa only [hc0, mul_one, mul_zero, zero_add, add_zero] using h8
    have h9' : c 4 * 4 + c 5 = 0 := by
      simpa only [hc0, mul_one, mul_zero, zero_add, add_zero] using h9
    have h5_2 : (2 : ZMod 5) * c 5 = 0 := by
      calc
        (2 : ZMod 5) * c 5 = (2 : ZMod 5) * c 5 + (5 : ZMod 5) * c 4 := by
          rw [zmod5_five_eq_zero]; ring
        _ = (c 4 + c 5) + (c 4 * 4 + c 5) := by ring
        _ = 0 := by rw [h8', h9', add_zero]
    have hc5 : c 5 = 0 := (mul_eq_zero.mp h5_2).resolve_left zmod5_two_ne_zero
    have hc4 : c 4 = 0 := by simpa only [hc5, add_zero] using h8'
    have h4' : c 2 + c 3 * 2 = 0 := by
      simpa only [hc0, hc4, hc5, mul_one, mul_zero, zero_mul, zero_add, add_zero] using h4
    have h5' : c 2 * 4 + c 3 * 2 = 0 := by
      simpa only [hc0, hc4, hc5, mul_one, mul_zero, zero_mul, zero_add, add_zero] using h5
    have hc2_2 : (2 : ZMod 5) * c 2 = 0 := by
      calc
        (2 : ZMod 5) * c 2 = (2 : ZMod 5) * c 2 - (5 : ZMod 5) * c 2 := by
          rw [zmod5_five_eq_zero]; ring
        _ = (c 2 + c 3 * 2) - (c 2 * 4 + c 3 * 2) := by ring
        _ = 0 := by rw [h4', h5', sub_self]
    have hc2 : c 2 = 0 := (mul_eq_zero.mp hc2_2).resolve_left zmod5_two_ne_zero
    have hc3_2 : c 3 * 2 = 0 := by simpa only [hc2, zero_add] using h4'
    have hc3 : c 3 = 0 := (mul_eq_zero.mp hc3_2).resolve_right zmod5_two_ne_zero
    have hc1 : c 1 = 0 := by
      simpa only [hc0, hc2, hc3, hc4, hc5, mul_one, mul_zero, zero_mul, zero_add, add_zero] using h0'
    intro a
    fin_cases a <;> assumption
  refine ⟨h2k, Submodule.span (ZMod 5) (Set.range (matCol zmod5N11WitnessMat)), hiso, ?_⟩
  rw [finrank_span_eq_card hli, Fintype.card_fin]

/-- **Exact Complex `ΣΠΣ` Complexity of `S^2_n` (`complex_exact_sym2_size`):**
For every `2 ≤ n`, the exact minimum number of multiplication gates required to compute `esym ℂ n 2`
by a homogeneous or unrestricted inhomogeneous `ΣΠΣ` circuit over `ℂ` is `(n + 1) / 2` (`⌈n/2⌉`). -/
theorem complex_exact_sym2_size {n : Nat} (hn : 2 ≤ n) :
    (∃ C : HomogSigmaPiSigma ℂ n 2,
      C.toSigmaPiSigma.toMvPoly = esym ℂ n 2 ∧ C.size = (n + 1) / 2) ∧
    (∀ C : SigmaPiSigma ℂ n, C.toMvPoly = esym ℂ n 2 → (n + 1) / 2 ≤ C.size) :=
  ⟨theorem5_complex_upper_bound n, fun C hC => theorem7_complex_lower_bound hn C hC⟩

/-- **Exact Complexity over Square-Root-Closed Characteristic-Zero Fields:**
For every `[Field F] [CharZero F]` with `IsSquareRootClosed F` and every `2 ≤ n`, the exact minimum
top fan-in for `esym F n 2` is `(n + 1) / 2`. -/
theorem squareRootClosed_charZero_exact_sym2_size (F : Type) [Field F] [CharZero F]
    (hsq : IsSquareRootClosed F) {n : Nat} (hn : 2 ≤ n) :
    (∃ C : HomogSigmaPiSigma F n 2,
      C.toSigmaPiSigma.toMvPoly = esym F n 2 ∧ C.size = (n + 1) / 2) ∧
    (∀ C : SigmaPiSigma F n, C.toMvPoly = esym F n 2 → (n + 1) / 2 ≤ C.size) :=
  ⟨theorem5_squareRootClosed_upper_bound F (by norm_num) hsq n,
    fun C hC => theorem7_charZero_lower_bound hn C hC⟩

/-- **Exact Complexity over Algebraically Closed Characteristic-Zero Fields:**
For every `[Field F] [CharZero F] [IsAlgClosed F]` and every `2 ≤ n`, the exact minimum top fan-in
for `esym F n 2` is `(n + 1) / 2`. -/
theorem algClosed_charZero_exact_sym2_size (F : Type) [Field F] [CharZero F] [IsAlgClosed F]
    {n : Nat} (hn : 2 ≤ n) :
    (∃ C : HomogSigmaPiSigma F n 2,
      C.toSigmaPiSigma.toMvPoly = esym F n 2 ∧ C.size = (n + 1) / 2) ∧
    (∀ C : SigmaPiSigma F n, C.toMvPoly = esym F n 2 → (n + 1) / 2 ≤ C.size) :=
  squareRootClosed_charZero_exact_sym2_size F (isSquareRootClosed_of_isAlgClosed F) hn

/-- **Strict Field Separation (`ℂ` vs Ordered Fields `ℝ` / `ℚ` for all `n ≥ 4`):**
For every `n ≥ 4`, `esym ℂ n 2` admits a homogeneous degree-2 `ΣΠΣ` circuit over `ℂ` of size
`(n + 1) / 2 < n - 1`, whereas every unrestricted inhomogeneous `ΣΠΣ` circuit computing `esym F n 2`
over any ordered field `F` (in particular `ℝ` and `ℚ`) requires at least `n - 1` multiplication
gates. -/
theorem complex_vs_ordered_exact_separation {n : Nat} (hn : 4 ≤ n) :
    (n + 1) / 2 < n - 1 ∧
    (∃ C : HomogSigmaPiSigma ℂ n 2,
      C.toSigmaPiSigma.toMvPoly = esym ℂ n 2 ∧ C.size = (n + 1) / 2) ∧
    (∀ (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
      (C : SigmaPiSigma F n), C.toMvPoly = esym F n 2 → n - 1 ≤ C.size) :=
  ⟨by omega, theorem5_complex_upper_bound n,
    fun _ _ _ _ C hC => theorem8_ordered_field_lower_bound C hC⟩

end PNP.SigmaPiSigmaComplexLB
