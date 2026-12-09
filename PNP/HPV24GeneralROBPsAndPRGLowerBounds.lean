/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.INW94SpectralExpanderCore
import PNP.INW94RecursiveGeneratorCore
import PNP.INW94ROBPAndNetworkFoolingTheorem
import PNP.HPV24SpectralINWLowerBoundCore
import PNP.HPV24ReversibleBacktrackingAndSpectralNorm
import PNP.HPV24WidthHSGAndOptimalINWExistence

/-!
# General ROBPs & Arbitrary-PRG / Spectral-Norm Seed Lower Bounds (HPV '24 Appendices A & C)

This module formalizes Appendices A and C of William M. Hoza, Edward Pyne, and Salil Vadhan,
*Limitations of the Impagliazzo–Nisan–Wigderson Pseudorandom Generator Against Permutation Branching
Programs* (COCOON '21, `doi:10.1007/978-3-030-89543-3_1` / Algorithmica 86:3153–3185, 2024,
`doi:10.1007/s00453-024-01251-2`):

1. **Appendix A (`Section 1`, Width-`3` General ROBPs & Brody–Verbin `Ω(log² n)`):**
   - Formalizes sequential layer evaluation (`stepFold`) and width-`3` non-regular reset automata
     (`blockLayer`, `repeatProgAux`) simulating Brody–Verbin hitting-set obstructions.
   - Proves `hpv24_lemma_A2` and `hpv24_theorem_A1`: any INW generator family that
     `(1 - exp(-n^(1/4)))`-hits width-`3` general ordered branching programs requires seed length
     `sINW 2 ℓ lam ≥ ℓ² / 1024` (`Ω(log² n)`).
2. **Appendix C (`Section 2`, Arbitrary-PRG & Spectral-Norm Seed Lower Bounds):**
   - Proves `maxNormLe_of_specNormLe`: spectral-norm fooling (`‖·‖₂ ≤ ε`) implies entrywise max-norm
     fooling (`‖·‖_∞ ≤ ε`) for width-`w` permutation ROBPs.
   - Proves `propC1_prg_lower_bound` and `hpv24_prop_C1`: every PRG (and hence every INW generator,
     even under spectral-norm fooling) `ε`-fooling width-`2` permutation ROBPs requires seed length
     `sINW d ℓ lam ≥ log₂(n d / ε) / 4 - 1` (`Ω(log(n d / ε))`), via `ZMod 2` linear algebra and
     balanced-bit XOR tests.
   - Proves `propC2_prg_lower_bound` and `hpv24_prop_C2`: every PRG `(1/3)`-fooling width-`w`
     permutation ROBPs (`1 ≤ w ≤ d ^ n`) requires seed length `sINW d ℓ lam ≥ log₂ w / 2 - 1`
     (`Ω(log w)`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false

namespace PNP.HPV24GeneralROBPsAndPRGLowerBounds

open scoped BigOperators Matrix
open Finset PNP.INW94SpectralExpanderCore PNP.INW94RecursiveGeneratorCore
open PNP.INW94ROBPAndNetworkFoolingTheorem PNP.HPV24SpectralINWLowerBoundCore
open PNP.HPV24ReversibleBacktrackingAndSpectralNorm PNP.HPV24WidthHSGAndOptimalINWExistence

/-! ## Section 1: Appendix A — Width-3 General ROBPs & Brody–Verbin `Ω(log² n)` -/

section AppendixA

/-- Sequential fold evaluation of layer family `L` for `len` steps starting from `start`. -/
def stepFold {w : ℕ} {Sym : Type} (L : ℕ → Layer w Sym) (start : ℕ) :
    (len : ℕ) → Fin w → (ℕ → Sym) → Fin w
  | 0, st, _ => st
  | n + 1, st, f => L (start + n) (stepFold L start n st f) (f (start + n))

/-- Splitting `stepFold` across two consecutive intervals `[start, start + a)` and
`[start + a, start + a + b)`. -/
theorem stepFold_add {w : ℕ} {Sym : Type} (L : ℕ → Layer w Sym) (start a : ℕ) :
    ∀ (b : ℕ) (st : Fin w) (f : ℕ → Sym),
      stepFold L start (a + b) st f = stepFold L (start + a) b (stepFold L start a st f) f
  | 0, _, _ => rfl
  | b + 1, st, f => by
    show stepFold L start ((a + b) + 1) st f = _
    dsimp only [stepFold]; rw [stepFold_add L start a b st f, add_assoc]

/-- Every `seqProg` evaluates identically to `stepFold` on any coordinate-agreeing map `f`. -/
theorem run_seqProg_eq_stepFold {w : ℕ} {Sym : Type} (L : ℕ → Layer w Sym) :
    ∀ (m offset : ℕ) (x : Word Sym m) (st : Fin w) (f : ℕ → Sym),
      (∀ j : Fin (2 ^ m), wordIdx x j = f (offset + j.1)) →
      run (seqProg L m offset) st x = stepFold L offset (2 ^ m) st f
  | 0, offset, x, st, f, hf => by
    have h0 : wordIdx (k := 0) x ⟨0, Nat.one_pos⟩ = f offset :=
      (hf ⟨0, Nat.one_pos⟩).trans (congrArg f (Nat.add_zero offset))
    have heq : (x : Sym) = f offset := h0
    change L offset st x = L offset st (f (offset + 0))
    rw [heq, add_zero]
  | m + 1, offset, p, st, f, hf => by
    obtain ⟨x₁, x₂⟩ := (p : Word Sym m × Word Sym m)
    have h1 : ∀ j : Fin (2 ^ m), wordIdx x₁ j = f (offset + j.1) := fun j => by
      have hj : j.1 < 2 ^ (m + 1) :=
        lt_of_lt_of_le j.2 (by rw [pow_succ', two_mul]; exact Nat.le_add_right _ _)
      simpa only [wordIdx, j.2, ↓reduceDIte] using hf ⟨j.1, hj⟩
    have h2 : ∀ j : Fin (2 ^ m), wordIdx x₂ j = f ((offset + 2 ^ m) + j.1) := fun j => by
      have hlt : 2 ^ m + j.1 < 2 ^ (m + 1) := by have := j.2; rw [pow_succ', two_mul]; omega
      have hnot : ¬ (2 ^ m + j.1 < 2 ^ m) := Nat.not_lt.mpr (Nat.le_add_right _ _)
      have := hf ⟨2 ^ m + j.1, hlt⟩
      simp only [wordIdx, hnot, ↓reduceDIte, Nat.add_sub_cancel_left] at this
      simpa only [Fin.eta, add_assoc] using this
    change run (seqProg L m (offset + 2 ^ m)) (run (seqProg L m offset) st x₁) x₂ =
      stepFold L offset (2 ^ (m + 1)) st f
    rw [run_seqProg_eq_stepFold L m offset x₁ st f h1,
      run_seqProg_eq_stepFold L m (offset + 2 ^ m) x₂ _ f h2, ← stepFold_add,
      show 2 ^ m + 2 ^ m = 2 ^ (m + 1) by rw [pow_succ', two_mul]]

/-- Width-3 non-regular block transition layer matching prefix pair `(px₀, py₀)` across length
`2 ^ (r₀ + 1)`: state `0` (matching), `1` (mismatched in block, resets `1 → 0` at `2^(r₀+1)-1`),
`2` (absorbing accept). -/
def blockLayer (s r₀ : ℕ) (px₀ py₀ : Fin s → Fin 2) (idx : ℕ) : Layer 3 (Fin 2) :=
  fun st a =>
    if st.1 = 2 then ⟨2, by omega⟩
    else if h1 : idx < s then
      if st.1 = 0 ∧ a = px₀ ⟨idx, h1⟩ then ⟨0, by omega⟩ else ⟨1, by omega⟩
    else if h2 : 2 ^ r₀ ≤ idx ∧ idx < 2 ^ r₀ + s then
      if st.1 = 0 ∧ a = py₀ ⟨idx - 2 ^ r₀, by omega⟩ then
        if idx + 1 = 2 ^ r₀ + s then ⟨2, by omega⟩ else ⟨0, by omega⟩
      else ⟨1, by omega⟩
    else if idx + 1 = 2 ^ (r₀ + 1) then ⟨0, by omega⟩
    else st

/-- State `2` is absorbing in `stepFold (blockLayer ...)`. -/
theorem stepFold_blockLayer_two {s r₀ : ℕ} (px₀ py₀ : Fin s → Fin 2)
    (start len : ℕ) (f : ℕ → Fin 2) :
    stepFold (blockLayer s r₀ px₀ py₀) start len ⟨2, by omega⟩ f = ⟨2, by omega⟩ := by
  induction len with
  | zero => rfl
  | succ n ih => dsimp only [stepFold]; rw [ih]; simp [blockLayer]

private theorem stepFold_blockLayer_idle {s r₀ start len : ℕ} (px₀ py₀ : Fin s → Fin 2)
    (f : ℕ → Fin 2) (h : ∀ k, k < len → ¬ (start + k < s) ∧
      ¬ (2 ^ r₀ ≤ start + k ∧ start + k < 2 ^ r₀ + s) ∧ start + k + 1 ≠ 2 ^ (r₀ + 1))
    (st : Fin 3) : stepFold (blockLayer s r₀ px₀ py₀) start len st f = st := by
  induction len with
  | zero => rfl
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := h k (Nat.lt_succ_self k)
    dsimp only [stepFold]; rw [ih fun j hj => h j (Nat.lt_succ_of_lt hj)]
    simp only [blockLayer, h1, h2, h3, ↓reduceDIte, ↓reduceIte]
    split_ifs with hs2
    · exact Fin.ext hs2.symm
    · rfl

private theorem stepFold_blockLayer_phase1 {s r₀ : ℕ} (hs_lt : s < 2 ^ r₀)
    (px₀ py₀ : Fin s → Fin 2) (f : ℕ → Fin 2) :
    ∀ n : ℕ, n ≤ s →
      stepFold (blockLayer s r₀ px₀ py₀) 0 n ⟨0, by omega⟩ f =
        if ∀ i : Fin s, i.1 < n → f i.1 = px₀ i then ⟨0, by omega⟩ else ⟨1, by omega⟩
  | 0, _ => by simp [stepFold]
  | n + 1, hn => by
    have hlt : n < s := by omega
    rw [stepFold, stepFold_blockLayer_phase1 hs_lt px₀ py₀ f n hlt.le, zero_add]
    by_cases hP : ∀ i : Fin s, i.1 < n → f i.1 = px₀ i
    · have hP_iff : (∀ i : Fin s, i.1 < n + 1 → f i.1 = px₀ i) ↔ f n = px₀ ⟨n, hlt⟩ :=
        ⟨fun h => h ⟨n, hlt⟩ (Nat.lt_succ_self n), fun he i hi => by
          by_cases hin : i.1 < n
          · exact hP i hin
          · have hieq : i = ⟨n, hlt⟩ := Fin.ext (Nat.eq_of_le_of_lt_succ (Nat.not_lt.mp hin) hi)
            rw [hieq]; exact he⟩
      by_cases he : f n = px₀ ⟨n, hlt⟩
      · have hP' := hP_iff.mpr he
        simp only [eq_true hP, eq_true hP', ↓reduceIte]; simp [blockLayer, hlt, he]
      · have hP' : ¬ ∀ i : Fin s, i.1 < n + 1 → f i.1 = px₀ i := fun h => he (hP_iff.mp h)
        simp only [eq_true hP, hP', ↓reduceIte]; simp [blockLayer, hlt, he]
    · have hP' : ¬ ∀ i : Fin s, i.1 < n + 1 → f i.1 = px₀ i :=
        fun h => hP fun i hi => h i (Nat.lt_succ_of_lt hi)
      simp only [hP, hP', ↓reduceIte]; simp [blockLayer, hlt]

private theorem stepFold_blockLayer_phase2_one {s r₀ : ℕ} (hs_lt : s < 2 ^ r₀)
    (px₀ py₀ : Fin s → Fin 2) (f : ℕ → Fin 2) :
    ∀ m : ℕ, m ≤ s →
      stepFold (blockLayer s r₀ px₀ py₀) (2 ^ r₀) m ⟨1, by omega⟩ f = ⟨1, by omega⟩
  | 0, _ => rfl
  | m + 1, hm => by
    rw [stepFold, stepFold_blockLayer_phase2_one hs_lt px₀ py₀ f m (by omega)]
    have hnot1 : ¬ (2 ^ r₀ + m < s) := by omega
    have hnot3 : 2 ^ r₀ + m + 1 ≠ 2 ^ (r₀ + 1) := by rw [pow_succ', two_mul]; omega
    simp [blockLayer, hnot1, hnot3]

private theorem stepFold_blockLayer_phase2_zero {s r₀ : ℕ} (hs_lt : s < 2 ^ r₀)
    (px₀ py₀ : Fin s → Fin 2) (f : ℕ → Fin 2) :
    ∀ m : ℕ, m < s →
      stepFold (blockLayer s r₀ px₀ py₀) (2 ^ r₀) m ⟨0, by omega⟩ f =
        if ∀ i : Fin s, i.1 < m → f (2 ^ r₀ + i.1) = py₀ i then ⟨0, by omega⟩ else ⟨1, by omega⟩
  | 0, _ => by simp [stepFold]
  | m + 1, hm => by
    have hm_lt : m < s := by omega
    rw [stepFold, stepFold_blockLayer_phase2_zero hs_lt px₀ py₀ f m hm_lt]
    have hnot1 : ¬ (2 ^ r₀ + m < s) := by omega
    have h2 : 2 ^ r₀ ≤ 2 ^ r₀ + m ∧ 2 ^ r₀ + m < 2 ^ r₀ + s := ⟨Nat.le_add_right _ _, by omega⟩
    have hnot_last : 2 ^ r₀ + m + 1 ≠ 2 ^ r₀ + s := by omega
    by_cases hP : ∀ i : Fin s, i.1 < m → f (2 ^ r₀ + i.1) = py₀ i
    · have hP_iff : (∀ i : Fin s, i.1 < m + 1 → f (2 ^ r₀ + i.1) = py₀ i) ↔
          f (2 ^ r₀ + m) = py₀ ⟨m, hm_lt⟩ :=
        ⟨fun h => h ⟨m, hm_lt⟩ (Nat.lt_succ_self m), fun he i hi => by
          by_cases him : i.1 < m
          · exact hP i him
          · have hieq : i = ⟨m, hm_lt⟩ := Fin.ext (Nat.eq_of_le_of_lt_succ (Nat.not_lt.mp him) hi)
            rw [hieq]; exact he⟩
      by_cases he : f (2 ^ r₀ + m) = py₀ ⟨m, hm_lt⟩
      · have hP' := hP_iff.mpr he
        simp only [eq_true hP, eq_true hP', ↓reduceIte]; simp [blockLayer, hnot1, h2, hnot_last, he]
      · have hP' : ¬ ∀ i : Fin s, i.1 < m + 1 → f (2 ^ r₀ + i.1) = py₀ i := fun h => he (hP_iff.mp h)
        simp only [eq_true hP, hP', ↓reduceIte]; simp [blockLayer, hnot1, h2, he]
    · have hP' : ¬ ∀ i : Fin s, i.1 < m + 1 → f (2 ^ r₀ + i.1) = py₀ i :=
        fun h => hP fun i hi => h i (Nat.lt_succ_of_lt hi)
      simp only [hP, hP', ↓reduceIte]; simp [blockLayer, hnot1, h2]

/-- Exact state after a single length-`2 ^ (r₀ + 1)` block evaluated from `st = 0`:
returns `2` iff the `s`-prefixes of both halves match `(px₀, py₀)`, and `0` otherwise. -/
theorem run_seqProg_blockLayer {s r₀ : ℕ} (hs1 : 1 ≤ s) (hs_lt : s < 2 ^ r₀)
    (px₀ py₀ : Fin s → Fin 2) (w₁ w₂ : Word (Fin 2) r₀) :
    run (seqProg (blockLayer s r₀ px₀ py₀) (r₀ + 1) 0) ⟨0, by omega⟩
        ((w₁, w₂) : Word (Fin 2) r₀ × Word (Fin 2) r₀) =
      if wordPrefix hs_lt.le w₁ = px₀ ∧ wordPrefix hs_lt.le w₂ = py₀ then ⟨2, by omega⟩
      else ⟨0, by omega⟩ := by
  let f : ℕ → Fin 2 := fun i =>
    if hi : i < 2 ^ (r₀ + 1) then wordIdx (k := r₀ + 1) ((w₁, w₂) : Word (Fin 2) (r₀ + 1)) ⟨i, hi⟩
    else ⟨0, by omega⟩
  rw [run_seqProg_eq_stepFold _ (r₀ + 1) 0 (w₁, w₂) ⟨0, by omega⟩ f (fun j => by simp [f, j.2])]
  have hf1 : ∀ j : Fin s, f j.1 = wordPrefix hs_lt.le w₁ j := fun j => by
    have hj1 : j.1 < 2 ^ r₀ := lt_of_lt_of_le j.2 hs_lt.le
    have hj2 : j.1 < 2 ^ (r₀ + 1) := lt_of_lt_of_le hj1 (by rw [pow_succ', two_mul]; omega)
    simp only [f, hj2, ↓reduceDIte, wordPrefix, wordIdx, hj1]
  have hf2 : ∀ j : Fin s, f (2 ^ r₀ + j.1) = wordPrefix hs_lt.le w₂ j := fun j => by
    have hj1 : j.1 < 2 ^ r₀ := lt_of_lt_of_le j.2 hs_lt.le
    have hj2 : 2 ^ r₀ + j.1 < 2 ^ (r₀ + 1) := by rw [pow_succ', two_mul]; omega
    simp only [f, hj2, ↓reduceDIte, wordPrefix, wordIdx, show ¬ (2 ^ r₀ + j.1 < 2 ^ r₀) by omega,
      Nat.add_sub_cancel_left]
  have hp1_iff : (∀ i : Fin s, i.1 < s → f i.1 = px₀ i) ↔ wordPrefix hs_lt.le w₁ = px₀ :=
    ⟨fun h => funext fun i => (hf1 i).symm.trans (h i i.2), fun h i _ => h ▸ hf1 i⟩
  have hp2_iff : (∀ i : Fin s, f (2 ^ r₀ + i.1) = py₀ i) ↔ wordPrefix hs_lt.le w₂ = py₀ :=
    ⟨fun h => funext fun i => (hf2 i).symm.trans (h i), fun h i => h ▸ hf2 i⟩
  have hpow2 : 2 ^ (r₀ + 1) = 2 ^ r₀ + 2 ^ r₀ := by rw [pow_succ', two_mul]
  have hS_phase1 := stepFold_blockLayer_phase1 hs_lt px₀ py₀ f s le_rfl
  have hS_idle1 : stepFold (blockLayer s r₀ px₀ py₀) 0 (2 ^ r₀) ⟨0, by omega⟩ f =
      stepFold (blockLayer s r₀ px₀ py₀) 0 s ⟨0, by omega⟩ f := by
    have hs_add : s + (2 ^ r₀ - s) = 2 ^ r₀ := by omega
    have hs1 := stepFold_add (blockLayer s r₀ px₀ py₀) 0 s (2 ^ r₀ - s) ⟨0, by omega⟩ f
    rw [hs_add, zero_add] at hs1; rw [hs1]
    exact stepFold_blockLayer_idle px₀ py₀ f (fun k hk => ⟨by omega, by omega, by omega⟩) _
  rw [hpow2, stepFold_add, zero_add, hS_idle1, hS_phase1]
  have step_split : ∀ (a b : ℕ) (st : Fin 3), a + b = 2 ^ r₀ →
      stepFold (blockLayer s r₀ px₀ py₀) (2 ^ r₀) (2 ^ r₀) st f =
        stepFold (blockLayer s r₀ px₀ py₀) (2 ^ r₀ + a) b
          (stepFold (blockLayer s r₀ px₀ py₀) (2 ^ r₀) a st f) f := by
    intro a b st hab
    have hs := stepFold_add (blockLayer s r₀ px₀ py₀) (2 ^ r₀) a b st f
    rwa [hab] at hs
  by_cases hm1 : wordPrefix hs_lt.le w₁ = px₀
  · have hm1' := hp1_iff.mpr hm1
    simp only [eq_true hm1', ↓reduceIte]
    rw [step_split ((s - 1) + 1 + (2 ^ r₀ - s - 1)) 1 ⟨0, by omega⟩ (by omega),
      stepFold_add, stepFold_add, stepFold_blockLayer_phase2_zero hs_lt px₀ py₀ f (s - 1) (by omega)]
    have hnot1 : ¬ (2 ^ r₀ + (s - 1) < s) := by omega
    have h2 : 2 ^ r₀ ≤ 2 ^ r₀ + (s - 1) ∧ 2 ^ r₀ + (s - 1) < 2 ^ r₀ + s := ⟨by omega, by omega⟩
    have hlast_idx : 2 ^ r₀ + (s - 1) + 1 = 2 ^ r₀ + s := by omega
    have htail_eq : 2 ^ r₀ + ((s - 1) + 1 + (2 ^ r₀ - s - 1)) = 2 ^ (r₀ + 1) - 1 := by rw [hpow2]; omega
    have htail1 : ¬ (2 ^ (r₀ + 1) - 1 < s) := by rw [hpow2]; omega
    have htail2 : ¬ (2 ^ r₀ ≤ 2 ^ (r₀ + 1) - 1 ∧ 2 ^ (r₀ + 1) - 1 < 2 ^ r₀ + s) := by rw [hpow2]; omega
    have htail3 : 2 ^ (r₀ + 1) - 1 + 1 = 2 ^ (r₀ + 1) := by rw [hpow2]; omega
    by_cases hm2 : wordPrefix hs_lt.le w₂ = py₀
    · have hm2' := hp2_iff.mpr hm2
      have hP2_prev : ∀ i : Fin s, i.1 < s - 1 → f (2 ^ r₀ + i.1) = py₀ i := fun i _ => hm2' i
      simp only [eq_true hP2_prev, ↓reduceIte]
      have hstep1 : stepFold (blockLayer s r₀ px₀ py₀) (2 ^ r₀ + (s - 1)) 1 ⟨0, by omega⟩ f =
          ⟨2, by omega⟩ := by
        dsimp only [stepFold]; simp [blockLayer, hnot1, h2, hlast_idx, hm2' ⟨s - 1, by omega⟩]
      rw [hstep1, stepFold_blockLayer_two, htail_eq]
      dsimp only [stepFold]; simp [hm1, hm2, blockLayer]
    · have hstep : stepFold (blockLayer s r₀ px₀ py₀) (2 ^ r₀ + (s - 1)) 1
          (if ∀ i : Fin s, i.1 < s - 1 → f (2 ^ r₀ + i.1) = py₀ i then ⟨0, by omega⟩ else ⟨1, by omega⟩)
          f = ⟨1, by omega⟩ := by
        dsimp only [stepFold]
        by_cases ha : ∀ i : Fin s, i.1 < s - 1 → f (2 ^ r₀ + i.1) = py₀ i
        · have hb : f (2 ^ r₀ + (s - 1)) ≠ py₀ ⟨s - 1, by omega⟩ := fun hb => by
            apply hm2; rw [← hp2_iff]; intro i
            by_cases his : i.1 < s - 1
            · exact ha i his
            · have hi := i.2; have hieq : i = ⟨s - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [hieq]; exact hb
          simp [eq_true ha, blockLayer, hnot1, h2, hb]
        · simp [ha, blockLayer, hnot1, h2]
      rw [hstep, stepFold_blockLayer_idle (start := 2 ^ r₀ + ((s - 1) + 1)) (len := 2 ^ r₀ - s - 1)
          px₀ py₀ f (fun k hk => ⟨by omega, by omega, by rw [hpow2]; omega⟩) _, htail_eq]
      dsimp only [stepFold]; simp [hm1, hm2, blockLayer, htail1, htail2, htail3]
  · have hm1' : ¬ ∀ i : Fin s, i.1 < s → f i.1 = px₀ i := fun h => hm1 (hp1_iff.mp h)
    simp only [hm1', ↓reduceIte]
    rw [step_split (s + (2 ^ r₀ - s - 1)) 1 ⟨1, by omega⟩ (by omega),
      stepFold_add, stepFold_blockLayer_phase2_one hs_lt px₀ py₀ f s le_rfl,
      stepFold_blockLayer_idle (start := 2 ^ r₀ + s) (len := 2 ^ r₀ - s - 1)
        px₀ py₀ f (fun k hk => ⟨by omega, by omega, by rw [hpow2]; omega⟩) _,
      show 2 ^ r₀ + (s + (2 ^ r₀ - s - 1)) = 2 ^ (r₀ + 1) - 1 by rw [hpow2]; omega]
    have htail1 : ¬ (2 ^ (r₀ + 1) - 1 < s) := by rw [hpow2]; omega
    have htail2 : ¬ (2 ^ r₀ ≤ 2 ^ (r₀ + 1) - 1 ∧ 2 ^ (r₀ + 1) - 1 < 2 ^ r₀ + s) := by rw [hpow2]; omega
    have htail3 : 2 ^ (r₀ + 1) - 1 + 1 = 2 ^ (r₀ + 1) := by rw [hpow2]; omega
    dsimp only [stepFold]; simp [hm1, blockLayer, htail1, htail2, htail3]

/-- State `2` is preserved across a full `blockLayer` block of length `2 ^ (r₀ + 1)`. -/
theorem run_seqProg_blockLayer_two {s r₀ : ℕ} (px₀ py₀ : Fin s → Fin 2)
    (w : Word (Fin 2) (r₀ + 1)) :
    run (seqProg (blockLayer s r₀ px₀ py₀) (r₀ + 1) 0) ⟨2, by omega⟩ w = ⟨2, by omega⟩ := by
  let f : ℕ → Fin 2 := fun i =>
    if hi : i < 2 ^ (r₀ + 1) then wordIdx (k := r₀ + 1) w ⟨i, hi⟩ else ⟨0, by omega⟩
  rw [run_seqProg_eq_stepFold _ (r₀ + 1) 0 w ⟨2, by omega⟩ f (fun j => by simp [f, j.2])]
  exact stepFold_blockLayer_two px₀ py₀ 0 (2 ^ (r₀ + 1)) f

/-- Repeat branching program `P : Prog w Sym m` across `2 ^ gap` consecutive blocks of
length `2 ^ m`, yielding a `Prog w Sym (m + gap)`. -/
def repeatProgAux {w : ℕ} {Sym : Type} {m : ℕ} (P : Prog w Sym m) :
    (gap : ℕ) → Prog w Sym (m + gap)
  | 0 => P
  | gap + 1 => ((repeatProgAux P gap, repeatProgAux P gap) : Prog w Sym (m + gap) × Prog w Sym (m + gap))

/-- Recursive block-avoidance predicate across `2 ^ gap` blocks of length `2 ^ (r₀ + 1)`. -/
def NoMatchInBlocks {s r₀ : ℕ} (hs : s ≤ 2 ^ r₀) (px₀ py₀ : Fin s → Fin 2) :
    (gap : ℕ) → Word (Fin 2) (r₀ + 1 + gap) → Prop
  | 0, w =>
    ¬ (wordPrefix hs (w : Word (Fin 2) r₀ × Word (Fin 2) r₀).1 = px₀ ∧
      wordPrefix hs (w : Word (Fin 2) r₀ × Word (Fin 2) r₀).2 = py₀)
  | gap + 1, p =>
    NoMatchInBlocks hs px₀ py₀ gap (p : Word (Fin 2) (r₀ + 1 + gap) × Word (Fin 2) (r₀ + 1 + gap)).1 ∧
    NoMatchInBlocks hs px₀ py₀ gap (p : Word (Fin 2) (r₀ + 1 + gap) × Word (Fin 2) (r₀ + 1 + gap)).2

private theorem avg_word_succ {α : Type} [Fintype α] [Nonempty α] {k : ℕ}
    (f : Word α k × Word α k → ℝ) :
    avg (fun w : Word α (k + 1) => f (w : Word α k × Word α k)) = avg f := rfl

/-- Induction over `repeatProgAux P_core`: preserves `0` iff no block hits `(px₀, py₀)`,
absorbs `2`, and fails uniformly with exact power `(uniFail P_core) ^ (2 ^ gap)`. -/
theorem repeatProgAux_properties {s r₀ : ℕ} (hs1 : 1 ≤ s) (hs_lt : s < 2 ^ r₀)
    (px₀ py₀ : Fin s → Fin 2) :
    let P_core := seqProg (blockLayer s r₀ px₀ py₀) (r₀ + 1) 0
    ∀ (gap : ℕ),
      (∀ w, run (repeatProgAux P_core gap) ⟨2, by omega⟩ w = ⟨2, by omega⟩) ∧
      (∀ w, run (repeatProgAux P_core gap) ⟨0, by omega⟩ w = ⟨0, by omega⟩ ∨
        run (repeatProgAux P_core gap) ⟨0, by omega⟩ w = ⟨2, by omega⟩) ∧
      (∀ w, NoMatchInBlocks hs_lt.le px₀ py₀ gap w →
        run (repeatProgAux P_core gap) ⟨0, by omega⟩ w = ⟨0, by omega⟩) ∧
      avg (fun w : Word (Fin 2) (r₀ + 1 + gap) =>
        if run (repeatProgAux P_core gap) ⟨0, by omega⟩ w = ⟨2, by omega⟩ then (0 : ℝ) else 1) =
        (1 - (1 : ℝ) / ((2 ^ (2 * s) : ℕ) : ℝ)) ^ (2 ^ gap) := by
  intro P_core gap
  induction gap with
  | zero =>
    refine ⟨run_seqProg_blockLayer_two px₀ py₀, ?_, ?_, ?_⟩
    · intro w; obtain ⟨w₁, w₂⟩ := (w : Word (Fin 2) r₀ × Word (Fin 2) r₀)
      change run P_core ⟨0, by omega⟩ (w₁, w₂) = _ ∨ run P_core ⟨0, by omega⟩ (w₁, w₂) = _
      rw [run_seqProg_blockLayer hs1 hs_lt px₀ py₀ w₁ w₂]; split_ifs <;> simp
    · intro w hw; obtain ⟨w₁, w₂⟩ := (w : Word (Fin 2) r₀ × Word (Fin 2) r₀)
      change run P_core ⟨0, by omega⟩ (w₁, w₂) = _
      rw [run_seqProg_blockLayer hs1 hs_lt px₀ py₀ w₁ w₂, ite_eq_right_iff.mpr fun h => absurd h hw]
    · let WEquiv : Word (Fin 2) (r₀ + 1) ≃ ((Fin s → Fin 2) × (Fin s → Fin 2)) ×
          ((Fin (2 ^ r₀ - s) → Fin 2) × (Fin (2 ^ r₀ - s) → Fin 2)) :=
        (Equiv.prodCongr (wordPrefixSplit hs_lt.le) (wordPrefixSplit hs_lt.le)).trans
          (Equiv.prodProdProdComm _ _ _ _)
      let ind : (Fin s → Fin 2) × (Fin s → Fin 2) → ℝ := fun q =>
        if q.1 = px₀ ∧ q.2 = py₀ then (0 : ℝ) else 1
      have hfun : (fun w : Word (Fin 2) (r₀ + 1) =>
          if run P_core ⟨0, by omega⟩ w = ⟨2, by omega⟩ then (0 : ℝ) else 1) =
          fun w => ind (WEquiv w).1 := funext fun w => by
        obtain ⟨w₁, w₂⟩ := (w : Word (Fin 2) r₀ × Word (Fin 2) r₀)
        change (if run P_core ⟨0, by omega⟩ (w₁, w₂) = ⟨2, by omega⟩ then (0 : ℝ) else 1) = _
        rw [run_seqProg_blockLayer hs1 hs_lt px₀ py₀ w₁ w₂]
        have hW : (WEquiv ((w₁, w₂) : Word (Fin 2) r₀ × Word (Fin 2) r₀)).1 =
            (wordPrefix hs_lt.le w₁, wordPrefix hs_lt.le w₂) := rfl
        dsimp only [ind]; rw [hW]
        by_cases hm : wordPrefix hs_lt.le w₁ = px₀ ∧ wordPrefix hs_lt.le w₂ = py₀ <;>
          simp [hm, Fin.ext_iff]
      haveI : Nonempty (Fin (2 ^ r₀ - s) → Fin 2) := ⟨fun _ => ⟨0, by omega⟩⟩
      change avg (fun w : Word (Fin 2) (r₀ + 1) =>
          if run P_core ⟨0, by omega⟩ w = ⟨2, by omega⟩ then (0 : ℝ) else 1) = _
      rw [pow_zero, pow_one, hfun, avg_equiv WEquiv (fun p => ind p.1), avg_prod]
      simp_rw [avg_const]
      have hcard : Fintype.card ((Fin s → Fin 2) × (Fin s → Fin 2)) = 2 ^ (2 * s) := by
        simp [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_add, two_mul]
      have h1sub : ind = fun q => 1 - (if q = (px₀, py₀) then (1 : ℝ) else 0) := by
        funext ⟨q₁, q₂⟩; dsimp only [ind]; by_cases h : q₁ = px₀ ∧ q₂ = py₀ <;> simp [h, Prod.ext_iff]
      rw [h1sub, avg_sub, avg_const]
      unfold avg; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hcard]
  | succ gap ih =>
    obtain ⟨ih2, ih0, ihnm, ihavg⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro w; obtain ⟨w₁, w₂⟩ := (w : Word _ _ × Word _ _)
      change run (repeatProgAux P_core gap) (run (repeatProgAux P_core gap) ⟨2, by omega⟩ w₁) w₂ = _
      rw [ih2 w₁, ih2 w₂]
    · intro w; obtain ⟨w₁, w₂⟩ := (w : Word _ _ × Word _ _)
      change run (repeatProgAux P_core gap) (run (repeatProgAux P_core gap) ⟨0, by omega⟩ w₁) w₂ = _ ∨
        run (repeatProgAux P_core gap) (run (repeatProgAux P_core gap) ⟨0, by omega⟩ w₁) w₂ = _
      rcases ih0 w₁ with h0 | h2
      · rw [h0]; exact ih0 w₂
      · rw [h2, ih2 w₂]; exact Or.inr rfl
    · intro w ⟨hw₁, hw₂⟩; obtain ⟨w₁, w₂⟩ := (w : Word _ _ × Word _ _)
      change run (repeatProgAux P_core gap) (run (repeatProgAux P_core gap) ⟨0, by omega⟩ w₁) w₂ = _
      rw [ihnm w₁ hw₁, ihnm w₂ hw₂]
    · let F : Word (Fin 2) (r₀ + 1 + gap) × Word (Fin 2) (r₀ + 1 + gap) → ℝ := fun p =>
        (if run (repeatProgAux P_core gap) ⟨0, by omega⟩ p.1 = ⟨2, by omega⟩ then (0 : ℝ) else 1) *
        (if run (repeatProgAux P_core gap) ⟨0, by omega⟩ p.2 = ⟨2, by omega⟩ then (0 : ℝ) else 1)
      have hprod_ind : ∀ w : Word (Fin 2) (r₀ + 1 + (gap + 1)),
          (if run (repeatProgAux P_core (gap + 1)) ⟨0, by omega⟩ w = ⟨2, by omega⟩ then (0 : ℝ) else 1) =
            F (w : Word (Fin 2) (r₀ + 1 + gap) × Word (Fin 2) (r₀ + 1 + gap)) := by
        intro w; obtain ⟨w₁, w₂⟩ := (w : Word _ _ × Word _ _)
        change (if run (repeatProgAux P_core gap)
            (run (repeatProgAux P_core gap) ⟨0, by omega⟩ w₁) w₂ = ⟨2, by omega⟩ then (0 : ℝ) else 1) = _
        dsimp only [F]
        rcases ih0 w₁ with h10 | h12 <;> rcases ih0 w₂ with h20 | h22
        · rw [h10, h20]; simp [Fin.ext_iff]
        · rw [h10, h22]; simp [Fin.ext_iff]
        · rw [h12, ih2 w₂, h20]; simp [Fin.ext_iff]
        · rw [h12, ih2 w₂, h22]; simp
      have havg_eq : avg (fun w : Word (Fin 2) ((r₀ + 1 + gap) + 1) =>
            if run (repeatProgAux P_core (gap + 1)) ⟨0, by omega⟩ w = ⟨2, by omega⟩ then (0 : ℝ) else 1) =
          avg (fun w : Word (Fin 2) ((r₀ + 1 + gap) + 1) => F (w : Word _ _ × Word _ _)) :=
        congrArg avg (funext fun w => hprod_ind w)
      change avg (fun w : Word (Fin 2) ((r₀ + 1 + gap) + 1) =>
          if run (repeatProgAux P_core (gap + 1)) ⟨0, by omega⟩ w = ⟨2, by omega⟩ then (0 : ℝ) else 1) = _
      rw [havg_eq, avg_word_succ F]
      dsimp only [F]
      rw [avg_prod]
      have hfact : ∀ w₁ : Word (Fin 2) (r₀ + 1 + gap),
          avg (fun w₂ : Word (Fin 2) (r₀ + 1 + gap) =>
            (if run (repeatProgAux P_core gap) ⟨0, by omega⟩ w₁ = ⟨2, by omega⟩ then (0 : ℝ) else 1) *
            (if run (repeatProgAux P_core gap) ⟨0, by omega⟩ w₂ = ⟨2, by omega⟩ then (0 : ℝ) else 1)) =
            (if run (repeatProgAux P_core gap) ⟨0, by omega⟩ w₁ = ⟨2, by omega⟩ then (0 : ℝ) else 1) *
            avg (fun w₂ : Word (Fin 2) (r₀ + 1 + gap) =>
              if run (repeatProgAux P_core gap) ⟨0, by omega⟩ w₂ = ⟨2, by omega⟩ then (0 : ℝ) else 1) :=
        fun w₁ => avg_const_mul _ _
      simp_rw [hfact, avg_mul_const, ihavg, pow_succ, mul_two, pow_add]

private theorem eq_prog_transport {w : ℕ} {Sym : Type} [Fintype Sym] [Nonempty Sym]
    {m n : ℕ} (h : m = n) (P : Prog w Sym m) (s : Fin w) (acc : Finset (Fin w)) :
    uniAccept (h ▸ P) s acc = uniAccept P s acc ∧
    ∀ x : Word Sym n, run (h ▸ P) s x = run P s (cast (congrArg (Word Sym) h.symm) x) := by
  subst h; exact ⟨rfl, fun _ => rfl⟩

private theorem tower_genAt_cast {d ℓ m n : ℕ} (T : INWGraphTower d ℓ)
    (h : m = n) (hm : m ≤ ℓ) (hn : n ≤ ℓ) (z : Seed (Fin d) (extLab ℓ T.deg) n) :
    cast (congrArg (Word (Fin d)) h.symm) (T.genAt n hn z) =
      T.genAt m hm (cast (congrArg (Seed (Fin d) (extLab ℓ T.deg)) h.symm) z) := by
  subst h; rfl

/-- Exact level-`(r.1 + 1)` generator behavior on `singleGraphTower`: every seed at level
`r.1 + 1` outputs `(x, Hr.nbr x e')`. -/
theorem singleGraphTower_genAt_r_succ {d ℓ : ℕ} (hd : 0 < d) (r : Fin ℓ) {dR : ℕ} (hdR : 0 < dR)
    (Hr : LabelledGraph (Word (Fin d) r.1) (Fin dR))
    (z : Seed (Fin d) (extLab ℓ (singleGraphDeg d ℓ r dR)) (r.1 + 1)) :
    ∃ (x : Word (Fin d) r.1) (e' : Fin dR),
      (singleGraphTower hd r hdR Hr).genAt (r.1 + 1) r.2 z =
        ((x, Hr.nbr x e') : Word (Fin d) (r.1 + 1)) := by
  obtain ⟨z₁, e⟩ := (z : Seed (Fin d) (extLab ℓ (singleGraphDeg d ℓ r dR)) r.1 ×
    extLab ℓ (singleGraphDeg d ℓ r dR) r.1)
  have hgen1 : (singleGraphTower hd r hdR Hr).genAt (r.1 + 1) r.2 (z₁, e) =
      (((singleGraphTower hd r hdR Hr).genAt r.1 r.2.le z₁,
        (singleGraphTower hd r hdR Hr).genAt r.1 r.2.le
          (((singleGraphTower hd r hdR Hr).graph r).nbr z₁
            (extLabEquiv (singleGraphTower hd r hdR Hr).deg r e))) :
        Word (Fin d) (r.1 + 1)) := rfl
  have hlt_false : ¬ (r.1 < r.1) := lt_irrefl r.1
  have hdeg : singleGraphDeg d ℓ r dR r = dR := by simp [singleGraphDeg]
  let e' : Fin dR := finCongr hdeg (extLabEquiv (singleGraphDeg d ℓ r dR) r e)
  have hnbr_r : ((singleGraphTower hd r hdR Hr).graph r).nbr z₁
        (extLabEquiv (singleGraphTower hd r hdR Hr).deg r e) =
      (singleGraphSeedEquivWord hd r dR r.1 le_rfl).symm
        (Hr.nbr (singleGraphSeedEquivWord hd r dR r.1 le_rfl z₁) e') := by
    dsimp only [singleGraphTower, relabelEdges]
    simp only [hlt_false, ↓reduceDIte, LabelledGraph.transport, Equiv.trans_apply,
      Equiv.symm_trans_apply, Equiv.cast_apply, Equiv.apply_symm_apply]; rfl
  refine ⟨singleGraphSeedEquivWord hd r dR r.1 le_rfl z₁, e', ?_⟩
  change (singleGraphTower hd r hdR Hr).genAt (r.1 + 1) r.2 (z₁, e) = _
  rw [hgen1]
  exact Prod.ext (singleGraphTower_genAt_le hd r hdR Hr r.1 le_rfl z₁)
    ((congrArg ((singleGraphTower hd r hdR Hr).genAt r.1 r.2.le) hnbr_r).trans
      ((singleGraphTower_genAt_le hd r hdR Hr r.1 le_rfl _).trans (Equiv.apply_symm_apply _ _)))

/-- **Lemma A.2 (`hpv24_lemma_A2`):**
For every `ℓ ≥ 424` (`n = 2 ^ ℓ`) and level `r : Fin ℓ` with `Nat.log 2 ℓ ≤ r.1` and
`4 * (r.1 + 1) ≤ ℓ`, if `n ^ (-1 / 64) < lam r`, there exist a tower `T : INWGraphTower 2 ℓ`
satisfying `lam` and a width-`3` general ordered branching program `B` with accept probability
`> 1 - exp(-n^(1/4))` that `T` never hits. -/
theorem hpv24_lemma_A2 {ℓ : ℕ} (hℓ : 424 ≤ ℓ) (r : Fin ℓ)
    (hr_lo : Nat.log 2 ℓ ≤ r.1) (hr_hi : 4 * (r.1 + 1) ≤ ℓ)
    {lam : Fin ℓ → ℝ} (hlam0 : ∀ i, 0 ≤ lam i)
    (hlam_r : ((2 ^ ℓ : ℕ) : ℝ) ^ (-(1 / 64 : ℝ)) < lam r) :
    ∃ (T : INWGraphTower 2 ℓ) (B : Prog 3 (Fin 2) ℓ) (acc : Finset (Fin 3)),
      SatisfiesConstraint T lam ∧
      (1 : ℝ) - Real.exp (-((2 ^ (ℓ / 4) : ℕ) : ℝ)) < uniAccept B ⟨0, Nat.succ_pos 2⟩ acc ∧
      ∀ z : Seed (Fin 2) (extLab ℓ T.deg) ℓ, run B ⟨0, Nat.succ_pos 2⟩ (T.gen z) ∉ acc := by
  let s := (ℓ + 7) / 8
  have hs_lt : s < 2 ^ r.1 := by
    have hℓ_lt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ℓ
    have h2log : 2 ^ (Nat.log 2 ℓ + 1) ≤ 2 * 2 ^ r.1 := by
      rw [pow_succ', two_mul]; have := two_pow_le_two_pow hr_lo; omega
    omega
  obtain ⟨dE, E, hdE_pos, hdE_sq, _, hE_spec⟩ := hpv24_prop5_4_pow2 (by omega : 53 ≤ s)
  have hdE_lt : dE < 2 ^ s := by nlinarith
  haveI : Nonempty (Fin (2 ^ s)) := ⟨⟨0, Nat.two_pow_pos s⟩⟩
  let x₀ : Fin (2 ^ s) := ⟨0, Nat.two_pow_pos s⟩
  have hrem_ne : (Finset.univ \ Finset.univ.image (E.nbr x₀)).Nonempty := by
    rw [← Finset.card_pos]
    have hsub := Finset.card_sdiff (s := Finset.univ.image (E.nbr x₀))
      (t := (Finset.univ : Finset (Fin (2 ^ s))))
    have hle : (Finset.univ.image (E.nbr x₀)).card ≤ dE := (Finset.card_image_le).trans (by simp)
    simp only [Finset.inter_univ, Finset.card_univ, Fintype.card_fin] at hsub; omega
  obtain ⟨y₀, hy₀⟩ := hrem_ne
  have hy₀_ne : ∀ eE : Fin dE, E.nbr x₀ eE ≠ y₀ := fun eE he =>
    (Finset.mem_sdiff.mp hy₀).2 (Finset.mem_image.mpr ⟨eE, Finset.mem_univ _, he⟩)
  have h2pos : 0 < (2 : ℕ) := by norm_num
  let px₀ := (baseDEquiv 2 s h2pos).symm x₀; let py₀ := (baseDEquiv 2 s h2pos).symm y₀
  haveI : Nonempty (Fin (2 ^ r.1 - s) → Fin 2) := ⟨fun _ => ⟨0, h2pos⟩⟩
  let dSuf := Fintype.card (Fin (2 ^ r.1 - s) → Fin 2)
  let Hr := prefixTensorWord h2pos hs_lt.le E
  have hdR_pos : 0 < dE * dSuf := Nat.mul_pos hdE_pos Fintype.card_pos
  have hE_le_lam : ((2 ^ s : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)) ≤ lam r := by
    have hpow : ((2 ^ ℓ : ℕ) : ℝ) ^ (1 / 64 : ℝ) ≤ ((2 ^ s : ℕ) : ℝ) ^ (1 / 8 : ℝ) := by
      rw [rpow_two_pow_cast, rpow_two_pow_cast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        have : (ℓ : ℝ) ≤ 8 * (s : ℝ) := by exact_mod_cast (by omega : ℓ ≤ 8 * s)
        linarith)
    have hs_pos : (0 : ℝ) ≤ ((2 ^ s : ℕ) : ℝ) := by positivity
    have hℓ_pos : (0 : ℝ) < ((2 ^ ℓ : ℕ) : ℝ) := by positivity
    rw [Real.rpow_neg hs_pos]
    calc (((2 ^ s : ℕ) : ℝ) ^ (1 / 8 : ℝ))⁻¹
        ≤ (((2 ^ ℓ : ℕ) : ℝ) ^ (1 / 64 : ℝ))⁻¹ := inv_anti₀ (Real.rpow_pos_of_pos hℓ_pos _) hpow
      _ = ((2 ^ ℓ : ℕ) : ℝ) ^ (-(1 / 64 : ℝ)) := (Real.rpow_neg hℓ_pos.le _).symm
      _ ≤ lam r := hlam_r.le
  let T := singleGraphTower h2pos r hdR_pos Hr
  have hT_sat : SatisfiesConstraint T lam :=
    singleGraphTower_satisfiesConstraint h2pos r hdR_pos hlam0
      ((prefixTensorWord_spec h2pos hdE_pos hs_lt.le hE_spec).mono hE_le_lam)
  let P_core := seqProg (blockLayer s r.1 px₀ py₀) (r.1 + 1) 0
  let gap := ℓ - (r.1 + 1)
  have hEq : r.1 + 1 + gap = ℓ := by omega
  let B_aux := repeatProgAux P_core gap
  let B : Prog 3 (Fin 2) ℓ := hEq ▸ B_aux
  let acc : Finset (Fin 3) := {⟨2, by omega⟩}
  refine ⟨T, B, acc, hT_sat, ?_, ?_⟩
  · have huni_eq : uniAccept B ⟨0, Nat.succ_pos 2⟩ acc =
        1 - avg (fun w : Word (Fin 2) (r.1 + 1 + gap) =>
          if run B_aux ⟨0, by omega⟩ w = ⟨2, by omega⟩ then (0 : ℝ) else 1) := by
      rw [(eq_prog_transport hEq B_aux ⟨0, by omega⟩ acc).1]; unfold uniAccept
      rw [show (fun w : Word (Fin 2) (r.1 + 1 + gap) =>
          if run B_aux ⟨0, by omega⟩ w ∈ acc then (1 : ℝ) else 0) =
          fun w => 1 - (if run B_aux ⟨0, by omega⟩ w = ⟨2, by omega⟩ then (0 : ℝ) else 1) from
          funext fun w => by simp only [acc, Finset.mem_singleton]; split_ifs <;> norm_num,
        avg_sub, avg_const]
    rw [huni_eq, (repeatProgAux_properties (by omega) hs_lt px₀ py₀ gap).2.2.2]
    have h1 : 1 - (1 : ℝ) / ((2 ^ (2 * s) : ℕ) : ℝ) ≤
        Real.exp (-((1 : ℝ) / ((2 ^ (2 * s) : ℕ) : ℝ))) := by
      linarith [Real.add_one_le_exp (-((1 : ℝ) / ((2 ^ (2 * s) : ℕ) : ℝ)))]
    have hnn : 0 ≤ 1 - (1 : ℝ) / ((2 ^ (2 * s) : ℕ) : ℝ) := by
      rw [sub_nonneg, div_le_one (by positivity)]; exact_mod_cast Nat.one_le_two_pow
    have hpow := pow_le_pow_left₀ hnn h1 (2 ^ gap)
    rw [← Real.exp_nat_mul] at hpow
    have h2m : 2 ^ (ℓ / 4 + 1) * 2 ^ (2 * s) ≤ 2 ^ gap := by
      rw [← pow_add]; exact two_pow_le_two_pow (by omega)
    have h2r : ((2 ^ (ℓ / 4) : ℕ) : ℝ) < ((2 ^ (ℓ / 4 + 1) : ℕ) : ℝ) := by
      exact_mod_cast (by rw [pow_succ', two_mul]; have := Nat.two_pow_pos (ℓ / 4); omega)
    have hexp_lt : ((2 ^ (ℓ / 4) : ℕ) : ℝ) < ((2 ^ gap : ℕ) : ℝ) * (1 / ((2 ^ (2 * s) : ℕ) : ℝ)) :=
      calc ((2 ^ (ℓ / 4) : ℕ) : ℝ) < ((2 ^ (ℓ / 4 + 1) : ℕ) : ℝ) := h2r
        _ ≤ ((2 ^ gap : ℕ) : ℝ) / ((2 ^ (2 * s) : ℕ) : ℝ) :=
            (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast h2m)
        _ = ((2 ^ gap : ℕ) : ℝ) * (1 / ((2 ^ (2 * s) : ℕ) : ℝ)) := by ring
    have hexp_bound : Real.exp (((2 ^ gap : ℕ) : ℝ) * (-((1 : ℝ) / ((2 ^ (2 * s) : ℕ) : ℝ)))) <
        Real.exp (-((2 ^ (ℓ / 4) : ℕ) : ℝ)) :=
      Real.exp_lt_exp.mpr (by linarith)
    linarith
  · intro z hmem
    have hrun := (eq_prog_transport hEq B_aux ⟨0, by omega⟩ acc).2 (T.gen z)
    dsimp only [B, INWGraphTower.gen] at hmem
    change run (hEq ▸ B_aux) ⟨0, by omega⟩ (T.gen z) ∈ acc at hmem
    rw [hrun] at hmem
    change run B_aux ⟨0, by omega⟩
      (cast (congrArg (Word (Fin 2)) hEq.symm) (T.genAt ℓ le_rfl z)) ∈ acc at hmem
    rw [tower_genAt_cast T hEq (by omega) le_rfl z] at hmem
    have hno : ∀ (m : ℕ) (hm : r.1 + 1 + m ≤ ℓ)
        (w : Seed (Fin 2) (extLab ℓ (singleGraphDeg 2 ℓ r (dE * dSuf))) (r.1 + 1 + m)),
        NoMatchInBlocks hs_lt.le px₀ py₀ m (T.genAt (r.1 + 1 + m) hm w) := by
      intro m; induction m with
      | zero =>
        intro hm w ⟨hp1, hp2⟩
        obtain ⟨x, e', hx⟩ := singleGraphTower_genAt_r_succ h2pos r hdR_pos Hr w
        change ((T.genAt (r.1 + 1) hm w : Word (Fin 2) (r.1 + 1)) :
          Word (Fin 2) r.1 × Word (Fin 2) r.1) = (x, Hr.nbr x e') at hx
        rw [hx] at hp1 hp2
        have hx0 : baseDEquiv 2 s h2pos (wordPrefix hs_lt.le x) = x₀ := by
          rw [hp1, Equiv.apply_symm_apply]
        have hy0 : baseDEquiv 2 s h2pos (wordPrefix hs_lt.le (Hr.nbr x e')) = y₀ := by
          rw [hp2, Equiv.apply_symm_apply]
        exact hy₀_ne (finProdFinEquiv.symm e').1
          (by rw [← hy0, prefixTensorWord_nbr_prefix h2pos hs_lt.le E x e', hx0])
      | succ m ih =>
        intro hm w
        obtain ⟨w₁, _⟩ := (w : Seed _ _ (r.1 + 1 + m) × extLab ℓ _ (r.1 + 1 + m))
        exact ⟨ih (by omega) w₁, ih (by omega) _⟩
    let z' := cast (congrArg (Seed (Fin 2) (extLab ℓ T.deg)) hEq.symm) z
    have h0 := (repeatProgAux_properties (by omega) hs_lt px₀ py₀ gap).2.2.1
      (T.genAt (r.1 + 1 + gap) hEq.le z') (hno gap hEq.le z')
    rw [h0] at hmem; simp only [acc, Finset.mem_singleton, Fin.ext_iff] at hmem; omega

/-- **Theorem A.1 (`hpv24_theorem_A1`):**
If `INW(2, lam)` `(1 - exp(-n^(1/4)))`-hits width-`3` general ordered branching programs of
length `n = 2 ^ ℓ`, then `sINW 2 ℓ lam ≥ Ω(log² n)`. -/
theorem hpv24_theorem_A1 {ℓ : ℕ} (hℓ : 1024 ≤ ℓ) {lam : Fin ℓ → ℝ} (hlam0 : ∀ i, 0 ≤ lam i)
    (hhsg : IsHSGGeneralROBP 2 ℓ lam 3 (1 - Real.exp (-((2 ^ (ℓ / 4) : ℕ) : ℝ)))) :
    (ℓ : ℝ) ^ 2 / 1024 ≤ sINW 2 ℓ lam := by
  let I : Finset (Fin ℓ) := Finset.univ.filter fun r : Fin ℓ =>
    Nat.log 2 ℓ ≤ r.1 ∧ 4 * (r.1 + 1) ≤ ℓ
  let lamHi : ℝ := ((2 ^ ℓ : ℕ) : ℝ) ^ (-(1 / 64 : ℝ))
  have hI_spec : ∀ r ∈ I, lam r ≤ lamHi := by
    intro r hr; rw [Finset.mem_filter] at hr
    by_contra hgt; push Not at hgt
    obtain ⟨T, B, acc, hT, huni, hmiss⟩ := hpv24_lemma_A2 (by omega) r hr.2.1 hr.2.2 hlam0 hgt
    obtain ⟨z, hz⟩ := hhsg T hT B ⟨0, Nat.succ_pos 2⟩ acc huni
    exact hmiss z hz
  have h64k : ∀ k : ℕ, 10 ≤ k → 64 * (k + 1) ≤ 2 ^ k := by
    intro k hk; induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk10 : k < 10
      · rw [show k + 1 = 10 by omega]; decide
      · have := ih (by omega); rw [pow_succ', two_mul]; omega
  have h10_log : 10 ≤ Nat.log 2 ℓ := log2_ge_of_pow_le (le_trans (by decide) hℓ)
  have hlog_le64 : Nat.log 2 ℓ + 1 ≤ ℓ / 64 := by
    have := (h64k (Nat.log 2 ℓ) h10_log).trans (Nat.pow_log_le_self 2 (by omega)); omega
  have hI_card : ℓ / 8 + 1 ≤ I.card := by
    let hi := ℓ / 4 - 1; let lo := Nat.log 2 ℓ
    have heq : { r : Fin ℓ // lo ≤ r.1 ∧ r.1 ≤ hi } ≃ Fin (hi + 1 - lo) :=
      { toFun := fun r => ⟨r.1.1 - lo, by have := r.2; dsimp only [lo, hi] at *; omega⟩
        invFun := fun k => ⟨⟨lo + k.1, by have := k.2; dsimp only [lo, hi] at *; omega⟩,
          Nat.le_add_right _ _, by have := k.2; dsimp only [lo, hi] at *; omega⟩
        left_inv := fun r => Subtype.ext (Fin.ext (by have := r.2; dsimp only; omega))
        right_inv := fun k => Fin.ext (by dsimp only; omega) }
    have hsub : Finset.univ.filter (fun r : Fin ℓ => lo ≤ r.1 ∧ r.1 ≤ hi) ⊆ I := fun r hr => by
      rw [Finset.mem_filter] at hr ⊢
      exact ⟨Finset.mem_univ _, hr.2.1, by dsimp only [hi] at *; omega⟩
    have hcard_f : (Finset.univ.filter fun r : Fin ℓ => lo ≤ r.1 ∧ r.1 ≤ hi).card = hi + 1 - lo := by
      simpa [Fintype.card_subtype] using Fintype.card_congr heq
    have hge := hcard_f ▸ Finset.card_le_card hsub
    dsimp only [hi, lo] at hge; omega
  have hHi_pos : 0 < lamHi := by dsimp only [lamHi]; positivity
  have hHi_half : lamHi ≤ 1 / 2 := by
    dsimp only [lamHi]
    have h2 : (2 : ℝ) ≤ ((2 ^ ℓ : ℕ) : ℝ) ^ (1 / 64 : ℝ) := by
      rw [rpow_two_pow_cast]
      have hexp : (2 : ℝ) ^ (1 : ℝ) ≤ (2 : ℝ) ^ ((ℓ : ℝ) * (1 / 64 : ℝ)) := by
        have h64 : (64 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (show 64 ≤ ℓ by omega)
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      simpa using hexp
    rw [Real.rpow_neg (by positivity), ← one_div]
    exact (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
  have hmain := hpv24_lemma2_7_sINW_uniform (by norm_num : 2 ≤ 2) (by omega) hlam0 I
    hHi_pos hHi_half hI_spec
  have hinv_eq : Real.logb 2 (1 / lamHi) = (ℓ : ℝ) / 64 := by
    have hpos : (0 : ℝ) < ((2 ^ ℓ : ℕ) : ℝ) := by positivity
    rw [show 1 / lamHi = (2 : ℝ) ^ ((ℓ : ℝ) / 64) by
      dsimp only [lamHi]; rw [one_div, Real.rpow_neg hpos.le, inv_inv, rpow_two_pow_cast]; ring_nf,
      Real.logb_rpow (by norm_num) (by norm_num)]
  have hℓ_r : (1024 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hlog2ℓ : 2 * Real.logb 2 ((ℓ : ℝ) * ((ℓ : ℝ) / 64)) ≤ (ℓ : ℝ) / 16 := by
    have h1 : ℓ ≤ 2 ^ (ℓ / 64) :=
      (Nat.lt_pow_succ_log_self (by norm_num) ℓ).le.trans (two_pow_le_two_pow hlog_le64)
    have hsq_nat : ℓ * ℓ ≤ 2 ^ (ℓ / 32) :=
      (Nat.mul_le_mul h1 h1).trans ((pow_add 2 _ _).symm ▸ two_pow_le_two_pow (by omega))
    have hbound : (ℓ : ℝ) * ((ℓ : ℝ) / 64) ≤ ((2 ^ (ℓ / 32) : ℕ) : ℝ) := by
      have : (ℓ : ℝ) * (ℓ : ℝ) ≤ ((2 ^ (ℓ / 32) : ℕ) : ℝ) := by exact_mod_cast hsq_nat
      linarith
    have hlog_bd : Real.logb 2 ((ℓ : ℝ) * ((ℓ : ℝ) / 64)) ≤ ((ℓ / 32 : ℕ) : ℝ) :=
      (Real.logb_le_logb_of_le (by norm_num) (by positivity) hbound).trans_eq (logb2_two_pow_nat _)
    have hdiv32 : ((ℓ / 32 : ℕ) : ℝ) ≤ (ℓ : ℝ) / 32 := by
      rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self ℓ 32
    linarith
  have hcard_r : (ℓ : ℝ) / 8 ≤ (I.card : ℝ) := by
    have : (ℓ : ℝ) ≤ 8 * (I.card : ℝ) := by exact_mod_cast (by omega : ℓ ≤ 8 * I.card)
    linarith
  rw [hinv_eq] at hmain
  calc (ℓ : ℝ) ^ 2 / 1024 = ((ℓ : ℝ) / 16) * ((ℓ : ℝ) / 64) := by ring
    _ ≤ ((I.card : ℝ) - 2 * Real.logb 2 ((ℓ : ℝ) * ((ℓ : ℝ) / 64))) * ((ℓ : ℝ) / 64) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ sINW 2 ℓ lam := hmain

end AppendixA

/-! ## Section 2: Appendix C — General PRG & Spectral-Norm Seed Lower Bounds -/

section AppendixC

/-- **Max-Norm vs. Spectral-Norm Entry Bound (`Appendix C`):**
every matrix `A` with spectral norm `≤ ε` (`SpecNormLe A ε`) has every entry bounded by `|A s t| ≤ ε`. -/
theorem maxNormLe_of_specNormLe {w : ℕ} {A : Matrix (Fin w) (Fin w) ℝ} {ε : ℝ}
    (hA : SpecNormLe A ε) (s t : Fin w) : |A s t| ≤ ε := by
  let x : Fin w → ℝ := Pi.single s (1 : ℝ)
  have hx := hA.2 x
  have hL : A s t ^ 2 ≤ ∑ j : Fin w, (∑ i : Fin w, x i * A i j) ^ 2 := by
    have hterm : A s t ^ 2 = (∑ i : Fin w, x i * A i t) ^ 2 := by
      congr 1; symm
      exact (Finset.sum_eq_single s (fun i _ hne => by simp [x, Pi.single_apply, hne])
        (fun h => absurd (Finset.mem_univ s) h)).trans (by simp [x])
    rw [hterm]
    exact Finset.single_le_sum (f := fun j : Fin w => (∑ i : Fin w, x i * A i j) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ t)
  have hR : ∑ i : Fin w, x i ^ 2 = 1 :=
    (Finset.sum_eq_single s (fun i _ hne => by simp [x, Pi.single_apply, hne])
      (fun h => absurd (Finset.mem_univ s) h)).trans (by simp [x])
  rw [hR, mul_one] at hx
  exact abs_le.mpr (abs_le_of_sq_le_sq' (hL.trans hx) hA.1)

private theorem zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have hv := ZMod.val_lt x
  by_cases h0 : x.val = 0
  · left; rw [← ZMod.natCast_zmod_val x, h0, Nat.cast_zero]
  · right; have h1 : x.val = 1 := by omega
    rw [← ZMod.natCast_zmod_val x, h1, Nat.cast_one]

private theorem zmod2_step_val (s : ZMod 2) (b : Bool) :
    (if b then 1 - s.val else s.val) = (s + if b then (1 : ZMod 2) else 0).val := by
  rcases zmod2_cases s with rfl | rfl <;> cases b <;> decide

private def balancedBit (d : ℕ) (a : Fin d) : Bool :=
  decide (a.1 < d / 2)

private theorem avg_balancedBit_bounds {d : ℕ} (hd : 2 ≤ d) (b : Bool) :
    (1 / 3 : ℝ) ≤ avg (fun a : Fin d => if balancedBit d a = b then (1 : ℝ) else 0) ∧
      avg (fun a : Fin d => if balancedBit d a = b then (1 : ℝ) else 0) ≤ 2 / 3 := by
  have hd_pos : 0 < d := by omega
  haveI : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
  have hcard : (Finset.univ.filter fun a : Fin d => balancedBit d a = true).card = d / 2 := by
    have heq : Fintype.card { a : Fin d // balancedBit d a = true } = Fintype.card (Fin (d / 2)) :=
      Fintype.card_congr
        { toFun := fun a => ⟨a.1.1, by simpa [balancedBit] using a.2⟩
          invFun := fun k => ⟨⟨k.1, by have := k.2; omega⟩, by simp [balancedBit, k.2]⟩
          left_inv := fun _ => Subtype.ext (Fin.ext rfl)
          right_inv := fun _ => Fin.ext rfl }
    simpa [Fintype.card_subtype, Fintype.card_fin] using heq
  have htrue : avg (fun a : Fin d => if balancedBit d a = true then (1 : ℝ) else 0) =
      ((d / 2 : ℕ) : ℝ) / (d : ℝ) := by
    unfold avg; rw [Finset.sum_boole, Fintype.card_fin, hcard]
  have hfalse : avg (fun a : Fin d => if balancedBit d a = false then (1 : ℝ) else 0) =
      1 - ((d / 2 : ℕ) : ℝ) / (d : ℝ) := by
    have h1 : (fun a : Fin d => if balancedBit d a = false then (1 : ℝ) else 0) =
        fun a => 1 - (if balancedBit d a = true then (1 : ℝ) else 0) :=
      funext fun a => by cases balancedBit d a <;> simp
    rw [← htrue, h1, avg_sub, avg_const]
  have hbd : (1 / 3 : ℝ) ≤ ((d / 2 : ℕ) : ℝ) / (d : ℝ) ∧
      ((d / 2 : ℕ) : ℝ) / (d : ℝ) ≤ 2 / 3 :=
    ⟨(le_div_iff₀ (by exact_mod_cast hd_pos)).mpr (by
        have : (d : ℝ) ≤ 3 * ((d / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : d ≤ 3 * (d / 2))
        linarith),
     (div_le_iff₀ (by exact_mod_cast hd_pos)).mpr (by
        have : 3 * ((d / 2 : ℕ) : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast (by omega : 3 * (d / 2) ≤ 2 * d)
        linarith)⟩
  cases b <;> [rw [hfalse]; rw [htrue]] <;> constructor <;> linarith

private def xorPermLayer {d : ℕ} (p : ℕ → Fin d → Bool) (idx : ℕ) : Layer 2 (Fin d) :=
  fun st a => if p idx a then ⟨1 - st.1, by omega⟩ else st

private theorem xorPermLayer_isPermLayer {d : ℕ} (p : ℕ → Fin d → Bool) (idx : ℕ) :
    IsPermLayer (xorPermLayer p idx) := fun a => by
  have hinv : Function.Involutive (fun st : Fin 2 => xorPermLayer p idx st a) := fun st => by
    dsimp only [xorPermLayer]; split_ifs <;> fin_cases st <;> simp
  exact hinv.bijective

private theorem stepFold_xorPermLayer {d : ℕ} (p : ℕ → Fin d → Bool) (f : ℕ → Fin d) :
    ∀ (len : ℕ) (st : Fin 2),
      stepFold (xorPermLayer p) 0 len st f =
        ⟨((st.1 : ZMod 2) + ∑ q : Fin len, if p q.1 (f q.1) then (1 : ZMod 2) else 0).val,
          ZMod.val_lt _⟩
  | 0, st => by
    apply Fin.ext
    simp only [stepFold, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    fin_cases st <;> decide
  | len + 1, st => by
    dsimp only [stepFold]
    rw [stepFold_xorPermLayer p f len st, zero_add]
    set s0 : ZMod 2 := (st.1 : ZMod 2) + ∑ q : Fin len, if p q.1 (f q.1) then (1 : ZMod 2) else 0
    have hsplit : (∑ q : Fin (len + 1), if p q.1 (f q.1) then (1 : ZMod 2) else 0) =
        (∑ q : Fin len, if p q.1 (f q.1) then (1 : ZMod 2) else 0) +
          (if p len (f len) then (1 : ZMod 2) else 0) := by
      rw [Fin.sum_univ_castSucc]; simp
    apply Fin.ext; dsimp only [xorPermLayer]; rw [hsplit, ← add_assoc]
    cases hp : p len (f len)
    · change s0.val = (s0 + 0).val; rw [add_zero]
    · change 1 - s0.val = (s0 + if true then (1 : ZMod 2) else 0).val; exact zmod2_step_val s0 true

private theorem run_seqProg_xorPermLayer {d ℓ : ℕ} (p : ℕ → Fin d → Bool) (w : Word (Fin d) ℓ) :
    run (seqProg (xorPermLayer p) ℓ 0) ⟨0, by omega⟩ w =
      ⟨(∑ q : Fin (2 ^ ℓ), if p q.1 (wordIdx w q) then (1 : ZMod 2) else 0).val,
        ZMod.val_lt _⟩ := by
  rw [run_seqProg_eq_stepFold _ ℓ 0 w ⟨0, by omega⟩ (fun j =>
      if h : j < 2 ^ ℓ then wordIdx w ⟨j, h⟩ else wordIdx w ⟨0, Nat.two_pow_pos ℓ⟩)
      (fun j => by simp [j.2]),
    stepFold_xorPermLayer]
  congr 1; refine congrArg ZMod.val ?_
  simp only [Fin.val_zero, Nat.cast_zero, zero_add]
  exact Finset.sum_congr rfl fun q _ => by simp [q.2]

private theorem propC1_deg_bound {d ℓ S : ℕ} (hd : 2 ≤ d) (hS : 0 < S)
    (G : Fin S → Word (Fin d) ℓ) {ε : ℝ} (hε : ε < 1 / 2)
    (hfools : ∀ (P : Prog 2 (Fin d) ℓ), IsPermProg P → ∀ (s t : Fin 2),
      |avg (fun z => if run P s (G z) = t then (1 : ℝ) else 0) - uniAccept P s {t}| ≤ ε) :
    d ≤ 2 * S := by
  have hd_pos : 0 < d := by omega
  haveI : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
  haveI : Nonempty (Fin S) := ⟨⟨0, hS⟩⟩
  let img := Finset.univ.image fun z : Fin S => wordIdx (G z) ⟨0, Nat.two_pow_pos ℓ⟩
  let p : ℕ → Fin d → Bool := fun idx a => decide (idx = 0 ∧ a ∉ img)
  let P := seqProg (xorPermLayer p) ℓ 0
  have hP : IsPermProg P := seqProg_isPermProg (xorPermLayer_isPermLayer p) _ _
  have hrun : ∀ w : Word (Fin d) ℓ,
      (run P ⟨0, by omega⟩ w = ⟨1, by omega⟩) ↔ wordIdx w ⟨0, Nat.two_pow_pos ℓ⟩ ∉ img := by
    intro w; rw [run_seqProg_xorPermLayer]
    have hsum : (∑ q : Fin (2 ^ ℓ), if p q.1 (wordIdx w q) then (1 : ZMod 2) else 0) =
        if p 0 (wordIdx w ⟨0, Nat.two_pow_pos ℓ⟩) then (1 : ZMod 2) else 0 :=
      Finset.sum_eq_single (⟨0, Nat.two_pow_pos ℓ⟩ : Fin (2 ^ ℓ))
        (fun q _ hq => by
          have hq0 : q.1 ≠ 0 := fun h => hq (Fin.ext h)
          simp [p, hq0])
        (fun h => absurd (Finset.mem_univ _) h)
    rw [Fin.ext_iff, hsum]
    by_cases hm : wordIdx w ⟨0, Nat.two_pow_pos ℓ⟩ ∉ img
    · have hp0 : p 0 (wordIdx w ⟨0, Nat.two_pow_pos ℓ⟩) = true := decide_eq_true ⟨rfl, hm⟩
      rw [hp0]; change (1 : ZMod 2).val = 1 ↔ _; rw [ZMod.val_one]; exact iff_of_true rfl hm
    · have hp0 : p 0 (wordIdx w ⟨0, Nat.two_pow_pos ℓ⟩) = false :=
        decide_eq_false fun h => hm h.2
      rw [hp0]; change (0 : ZMod 2).val = 1 ↔ _; rw [ZMod.val_zero]; exact iff_of_false (by decide) hm
  have hG0 : avg (fun z => if run P ⟨0, by omega⟩ (G z) = ⟨1, by omega⟩ then (1 : ℝ) else 0) = 0 := by
    have hz_eq : (fun z : Fin S =>
        if run P ⟨0, by omega⟩ (G z) = ⟨1, by omega⟩ then (1 : ℝ) else 0) = fun _ => 0 := by
      funext z
      have hz : wordIdx (G z) ⟨0, Nat.two_pow_pos ℓ⟩ ∈ img :=
        Finset.mem_image_of_mem _ (Finset.mem_univ z)
      simp only [hrun (G z), hz, not_true_eq_false, ↓reduceIte]
    rw [hz_eq, avg_const]
  have hU : uniAccept P ⟨0, by omega⟩ {⟨1, by omega⟩} = 1 - (img.card : ℝ) / (d : ℝ) := by
    unfold uniAccept; simp_rw [Finset.mem_singleton, hrun]
    let eqHd : (Fin 1 → Fin d) ≃ Fin d :=
      { toFun := fun f => f ⟨0, Nat.one_pos⟩
        invFun := fun a _ => a
        left_inv := fun f => funext fun i => congrArg f (Fin.ext (by omega : 0 = i.1))
        right_inv := fun _ => rfl }
    let e1 : Word (Fin d) ℓ ≃ Fin d × (Fin (2 ^ ℓ - 1) → Fin d) :=
      (wordPrefixSplit (Nat.one_le_two_pow : 1 ≤ 2 ^ ℓ)).trans (Equiv.prodCongr eqHd (Equiv.refl _))
    have hcoord : ∀ x : Word (Fin d) ℓ, wordIdx x ⟨0, Nat.two_pow_pos ℓ⟩ = (e1 x).1 := fun _ => rfl
    have hrew : (fun x : Word (Fin d) ℓ =>
          if wordIdx x ⟨0, Nat.two_pow_pos ℓ⟩ ∉ img then (1 : ℝ) else 0) =
        fun x => if (e1 x).1 ∉ img then (1 : ℝ) else 0 := funext fun x => by rw [hcoord x]
    rw [hrew, avg_equiv e1 (fun y : Fin d × (Fin (2 ^ ℓ - 1) → Fin d) =>
      if y.1 ∉ img then (1 : ℝ) else 0), avg_prod]
    simp_rw [show ∀ a : Fin d, avg (fun _ : Fin (2 ^ ℓ - 1) → Fin d =>
        if a ∉ img then (1 : ℝ) else 0) = if a ∉ img then 1 else 0 from fun _ => avg_const _]
    have hcompl : (Finset.univ.filter fun a : Fin d => a ∉ img).card = d - img.card := by
      rw [show (Finset.univ.filter fun a : Fin d => a ∉ img) = Finset.univ \ img from by ext; simp,
        Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    unfold avg; rw [Finset.sum_boole, Fintype.card_fin, hcompl,
      Nat.cast_sub ((Finset.card_le_univ _).trans_eq (Fintype.card_fin d))]
    field_simp [show (d : ℝ) ≠ 0 by positivity]
  have hdiff := hfools P hP ⟨0, by omega⟩ ⟨1, by omega⟩
  rw [hG0, hU, zero_sub, abs_neg] at hdiff
  have himg_S : img.card ≤ S := Finset.card_image_le.trans (by simp)
  have hnn : 0 ≤ 1 - (img.card : ℝ) / (d : ℝ) := by
    rw [sub_nonneg, div_le_one (by exact_mod_cast hd_pos)]
    exact_mod_cast (Finset.card_le_univ img).trans_eq (Fintype.card_fin d)
  rw [abs_of_nonneg hnn] at hdiff
  by_contra hlt; push Not at hlt
  have h2_lt : 2 * (img.card : ℝ) < (d : ℝ) := by
    exact_mod_cast (by omega : 2 * img.card < d)
  have h1 : (img.card : ℝ) / (d : ℝ) < 1 / 2 := by
    rw [div_lt_iff₀ (by exact_mod_cast hd_pos)]; linarith
  linarith

private theorem propC1_len_bound {d ℓ S : ℕ} (hd : 2 ≤ d) (hS : 0 < S)
    (G : Fin S → Word (Fin d) ℓ) {ε : ℝ} (hε : ε < 1 / 3)
    (hfools : ∀ (P : Prog 2 (Fin d) ℓ), IsPermProg P → ∀ (s t : Fin 2),
      |avg (fun z => if run P s (G z) = t then (1 : ℝ) else 0) - uniAccept P s {t}| ≤ ε) :
    2 ^ ℓ ≤ S := by
  have hd_pos : 0 < d := by omega
  haveI : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
  haveI : Nonempty (Fin S) := ⟨⟨0, hS⟩⟩
  by_contra hlt; push Not at hlt
  let w : Fin (2 ^ ℓ) → (Fin S → ZMod 2) := fun i x =>
    if balancedBit d (wordIdx (G x) i) then 1 else 0
  have hex_rel : ∃ z : Fin (2 ^ ℓ) → ZMod 2, (∃ i₀, z i₀ = 1) ∧
      ∀ x : Fin S, ∑ i : Fin (2 ^ ℓ), z i * w i x = 0 := by
    by_cases hinj : Function.Injective w
    · have hfin : Module.finrank (ZMod 2) (Fin S → ZMod 2) < (Finset.univ.image w).card := by
        rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Finset.card_image_of_injective _ hinj,
          Finset.card_univ, Fintype.card_fin]
        exact hlt
      obtain ⟨g, hgsum, v₀, hv₀_mem, hv₀_ne⟩ := Module.exists_nontrivial_relation_of_finrank_lt_card hfin
      obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp hv₀_mem
      refine ⟨fun i => g (w i), ⟨i₀, ?_⟩, fun x => ?_⟩
      · have hne0 : g (w i₀) ≠ 0 := hi₀ ▸ hv₀_ne
        rcases zmod2_cases (g (w i₀)) with h0 | h1
        · exact absurd h0 hne0
        · exact h1
      · have hsum' : ∑ i : Fin (2 ^ ℓ), g (w i) • w i = 0 := by
          rwa [← Finset.sum_image (f := fun e => g e • e) (fun a _ b _ h => hinj h)]
        have hpt := congrFun hsum' x
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hpt
    · rw [Function.Injective] at hinj; push Not at hinj
      obtain ⟨i, j, hij, hne⟩ := hinj
      refine ⟨fun k => if k = i ∨ k = j then 1 else 0, ⟨i, by simp⟩, fun x => ?_⟩
      have h1 : ∀ k : Fin (2 ^ ℓ), (if k = i ∨ k = j then (1 : ZMod 2) else 0) * w k x =
          if k = i then w i x else if k = j then w j x else 0 := fun k => by
        by_cases ki : k = i <;> by_cases kj : k = j <;> simp [ki, kj, hne.symm]
      simp_rw [h1]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have hi_term : (if i = i then w i x else if i = j then w j x else 0) = w i x := by simp
      have her : ∑ k ∈ Finset.univ.erase i,
          (if k = i then w i x else if k = j then w j x else 0) = w j x := by
        have h2 : ∑ k ∈ Finset.univ.erase i,
              (if k = i then w i x else if k = j then w j x else 0) =
            ∑ k ∈ Finset.univ.erase i, (if k = j then w j x else 0) :=
          Finset.sum_congr rfl fun k hk => by simp [(Finset.mem_erase.mp hk).1]
        rw [h2]; simp [Finset.mem_erase, hne.symm]
      rw [hi_term, her, hij]; exact CharTwo.add_self_eq_zero _
  obtain ⟨z, ⟨i₀, hi₀⟩, hz⟩ := hex_rel
  let p : ℕ → Fin d → Bool := fun idx a =>
    if h : idx < 2 ^ ℓ then decide (z ⟨idx, h⟩ = 1 ∧ balancedBit d a = true) else false
  let P := seqProg (xorPermLayer p) ℓ 0
  have hP : IsPermProg P := seqProg_isPermProg (xorPermLayer_isPermLayer p) _ _
  have hrun : ∀ u : Word (Fin d) ℓ,
      (run P ⟨0, by omega⟩ u = ⟨1, by omega⟩) ↔
        (∑ q : Fin (2 ^ ℓ), z q * (if balancedBit d (wordIdx u q) then (1 : ZMod 2) else 0)) = 1 := by
    intro u; rw [run_seqProg_xorPermLayer]
    have hsum : (∑ q : Fin (2 ^ ℓ), if p q.1 (wordIdx u q) then (1 : ZMod 2) else 0) =
        ∑ q : Fin (2 ^ ℓ), z q * (if balancedBit d (wordIdx u q) then (1 : ZMod 2) else 0) :=
      Finset.sum_congr rfl fun q _ => by
        simp only [p, q.2, ↓reduceDIte]
        rcases zmod2_cases (z q) with hz0 | hz1
        · cases hbq : balancedBit d (wordIdx u q) <;> simp [hz0, hbq]
        · cases hbq : balancedBit d (wordIdx u q) <;> simp [hz1, hbq]
    rw [Fin.ext_iff, hsum]
    set s0 : ZMod 2 := ∑ q : Fin (2 ^ ℓ), z q * (if balancedBit d (wordIdx u q) then 1 else 0)
    rcases zmod2_cases s0 with hs | hs <;> rw [hs] <;> simp [ZMod.val_zero, ZMod.val_one]
  have hG0 : avg (fun x => if run P ⟨0, by omega⟩ (G x) = ⟨1, by omega⟩ then (1 : ℝ) else 0) = 0 := by
    convert avg_const (α := Fin S) (0 : ℝ) using 2
    funext x
    have hnot : run P ⟨0, by omega⟩ (G x) ≠ ⟨1, by omega⟩ := fun hacc => by
      have h1 := (hrun (G x)).mp hacc
      have h0 : (∑ i : Fin (2 ^ ℓ),
          z i * (if balancedBit d (wordIdx (G x) i) = true then (1 : ZMod 2) else 0)) = 0 := by
        simpa [w] using hz x
      rw [h0] at h1; exact zero_ne_one h1
    simpa using hnot
  have hU_ge : (1 / 3 : ℝ) ≤ uniAccept P ⟨0, by omega⟩ {⟨1, by omega⟩} := by
    unfold uniAccept; simp_rw [Finset.mem_singleton, hrun]
    let Rem := { j : Fin (2 ^ ℓ) // j ≠ i₀ }
    let eW : Word (Fin d) ℓ ≃ (Rem → Fin d) × Fin d :=
      (wordIdxEquiv (α := Fin d) ℓ).trans
        { toFun := fun f => (fun j => f j.1, f i₀)
          invFun := fun p j => if h : j = i₀ then p.2 else p.1 ⟨j, h⟩
          left_inv := fun f => funext fun j => by by_cases h : j = i₀ <;> simp [h]
          right_inv := fun p => Prod.ext (funext fun j => by simp [j.2]) (by simp) }
    rw [← avg_equiv eW.symm (fun u : Word (Fin d) ℓ =>
      if (∑ q : Fin (2 ^ ℓ), z q * (if balancedBit d (wordIdx u q) then (1 : ZMod 2) else 0)) = 1
      then (1 : ℝ) else 0)]
    have hsum_split : ∀ (rest : Rem → Fin d) (σ : Fin d),
        (∑ q : Fin (2 ^ ℓ), z q * (if balancedBit d (wordIdx (eW.symm (rest, σ)) q) then (1 : ZMod 2) else 0)) =
          (if balancedBit d σ then (1 : ZMod 2) else 0) +
            ∑ j : Rem, z j.1 * (if balancedBit d (rest j) then (1 : ZMod 2) else 0) := by
      intro rest σ
      have hterm : ∀ q : Fin (2 ^ ℓ),
          z q * (if balancedBit d (wordIdx (eW.symm (rest, σ)) q) then (1 : ZMod 2) else 0) =
            if h : q = i₀ then (if balancedBit d σ then (1 : ZMod 2) else 0)
            else z q * (if balancedBit d (rest ⟨q, h⟩) then (1 : ZMod 2) else 0) := fun q => by
        have hw : wordIdx (eW.symm (rest, σ)) q = if h : q = i₀ then σ else rest ⟨q, h⟩ := by
          change wordIdx (wordOfFn fun j => if h : j = i₀ then σ else rest ⟨j, h⟩) q = _
          exact wordIdx_wordOfFn _ q
        rw [hw]; by_cases h : q = i₀ <;> simp [h, hi₀]
      simp_rw [hterm]
      let gq : Fin (2 ^ ℓ) → ZMod 2 := fun q =>
        if h : q = i₀ then (if balancedBit d σ then (1 : ZMod 2) else 0)
        else z q * (if balancedBit d (rest ⟨q, h⟩) then (1 : ZMod 2) else 0)
      change ∑ q : Fin (2 ^ ℓ), gq q = _
      rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin (2 ^ ℓ))) gq (Finset.mem_univ i₀)]
      have h0 : gq i₀ = if balancedBit d σ then (1 : ZMod 2) else 0 := by simp [gq]
      have htail_eq : ∑ q ∈ (Finset.univ : Finset (Fin (2 ^ ℓ))).erase i₀, gq q =
          ∑ j : Rem, z j.1 * (if balancedBit d (rest j) then (1 : ZMod 2) else 0) := by
        refine (Finset.sum_nbij (fun j : Rem => j.1)
          (fun j _ => Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun q hq => ⟨⟨q, (Finset.mem_erase.mp hq).1⟩, Finset.mem_univ _, rfl⟩)
          (fun j _ => by simp [gq, j.2])).symm
      rw [h0, htail_eq]
    rw [avg_prod]
    calc (1 / 3 : ℝ) = avg (fun _ : Rem → Fin d => (1 / 3 : ℝ)) := (avg_const _).symm
      _ ≤ avg (fun rest : Rem → Fin d => avg (fun σ : Fin d =>
          if (∑ q : Fin (2 ^ ℓ), z q *
              (if balancedBit d (wordIdx (eW.symm (rest, σ)) q) then (1 : ZMod 2) else 0)) = 1
          then (1 : ℝ) else 0)) := avg_mono fun rest => by
            let tail : ZMod 2 := ∑ j : Rem, z j.1 * (if balancedBit d (rest j) then 1 else 0)
            have hcond : ∀ σ : Fin d, ((∑ q : Fin (2 ^ ℓ), z q *
                (if balancedBit d (wordIdx (eW.symm (rest, σ)) q) then (1 : ZMod 2) else 0)) = 1) ↔
                (balancedBit d σ = decide (tail = 0)) := fun σ => by
              rw [hsum_split rest σ]
              change ((if balancedBit d σ then (1 : ZMod 2) else 0) + tail = 1) ↔
                (balancedBit d σ = decide (tail = 0))
              have h2z : (1 + 1 : ZMod 2) = 0 := by decide
              rcases zmod2_cases tail with ht | ht <;> cases hb : balancedBit d σ <;>
                simp [ht, hb, h2z]
            simp_rw [hcond]; exact (avg_balancedBit_bounds hd (decide (tail = 0))).1
  have hdiff := hfools P hP ⟨0, by omega⟩ ⟨1, by omega⟩
  rw [hG0, zero_sub, abs_neg, abs_of_nonneg (by linarith)] at hdiff
  linarith

private theorem propC1_eps_bound {d ℓ S : ℕ} (hd : 2 ≤ d) (_hℓ : 1 ≤ ℓ) (hS : 0 < S)
    (G : Fin S → Word (Fin d) ℓ) {ε : ℝ}
    (hε_lo : (2 : ℝ) ^ (-((2 ^ ℓ : ℕ) : ℝ)) ≤ ε) (_hε_hi : ε < 1 / 3)
    (hfools : ∀ (P : Prog 2 (Fin d) ℓ), IsPermProg P → ∀ (s t : Fin 2),
      |avg (fun z => if run P s (G z) = t then (1 : ℝ) else 0) - uniAccept P s {t}| ≤ ε) :
    1 / (6 * ε) ≤ (S : ℝ) ^ 2 := by
  have hd_pos : 0 < d := by omega
  have hε0 : 0 < ε := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hε_lo
  haveI : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
  haveI : Nonempty (Fin S) := ⟨⟨0, hS⟩⟩
  by_cases hε6 : 1 / 6 ≤ ε
  · have : 1 / (6 * ε) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have hS1 : (1 : ℝ) ≤ (S : ℝ) ^ 2 := by exact_mod_cast (show 1 ≤ S ^ 2 by nlinarith)
    exact this.trans hS1
  push Not at hε6
  let q := Nat.ceil (1 / (2 * ε))
  have h3lt : (3 : ℝ) < 1 / (2 * ε) := (lt_div_iff₀ (by positivity)).mpr (by linarith)
  have h4q : 4 ≤ q := by
    by_contra hlt; push Not at hlt
    have hq3 : (q : ℝ) ≤ 3 := by exact_mod_cast (by omega : q ≤ 3)
    linarith [Nat.le_ceil (1 / (2 * ε))]
  let l := Nat.log 3 (q - 1)
  have h3l_lt : ((3 ^ l : ℕ) : ℝ) < 1 / (2 * ε) := by
    have hpow := Nat.pow_log_le_self 3 (by omega : q - 1 ≠ 0)
    have hle_qm1 : ((3 ^ l : ℕ) : ℝ) ≤ (q : ℝ) - 1 := by
      have h1 : ((3 ^ l : ℕ) : ℝ) ≤ ((q - 1 : ℕ) : ℝ) := by exact_mod_cast hpow
      rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one] at h1
      exact h1
    have hceil_lt : (q : ℝ) - 1 < 1 / (2 * ε) := by
      by_contra hle; push Not at hle
      have hle_ceil : q ≤ q - 1 := Nat.ceil_le.mpr (by
        have : (q - 1 : ℝ) = ((q - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega), Nat.cast_one]
        linarith)
      omega
    exact hle_qm1.trans_lt hceil_lt
  have h1_6eps : 1 / (6 * ε) ≤ ((3 ^ l : ℕ) : ℝ) := by
    have hlt3 : q - 1 < 3 ^ (l + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 3) (q - 1)
    have hle_3 : (q : ℝ) ≤ ((3 ^ (l + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : q ≤ 3 ^ (l + 1))
    have h1 : 1 / (2 * ε) ≤ 3 * ((3 ^ l : ℕ) : ℝ) := by
      have := (Nat.le_ceil (1 / (2 * ε))).trans hle_3
      rwa [pow_succ', Nat.cast_mul, Nat.cast_ofNat] at this
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 2 * ε)
    rw [one_div_mul_cancel (by positivity)] at h2
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hl_le : l ≤ 2 ^ ℓ := by
    have hinv : 1 / ε ≤ ((2 ^ (2 ^ ℓ) : ℕ) : ℝ) := by
      have hpow_r : ((2 ^ (2 ^ ℓ) : ℕ) : ℝ) = ((2 : ℝ) ^ (-((2 ^ ℓ : ℕ) : ℝ)))⁻¹ := by
        rw [Real.rpow_neg (by norm_num), inv_inv, Real.rpow_natCast]; norm_cast
      rw [hpow_r, one_div]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _) hε_lo
    have hlt_pow : 3 ^ l < 3 ^ (2 ^ ℓ) := by
      have h23 : ((2 ^ (2 ^ ℓ) : ℕ) : ℝ) ≤ ((3 ^ (2 ^ ℓ) : ℕ) : ℝ) := by
        exact_mod_cast Nat.pow_le_pow_left (by norm_num) (2 ^ ℓ)
      have hdiv2 : 1 / (2 * ε) = (1 / ε) / 2 := by ring
      have hpos3 : (0 : ℝ) ≤ ((3 ^ (2 ^ ℓ) : ℕ) : ℝ) := by positivity
      have h1 : ((3 ^ l : ℕ) : ℝ) < ((3 ^ (2 ^ ℓ) : ℕ) : ℝ) := by linarith
      exact_mod_cast h1
    exact ((Nat.pow_lt_pow_iff_right (by norm_num : 1 < 3)).mp hlt_pow).le
  have h2l_le_S : 2 ^ l ≤ S := by
    have hmain : ∀ a : Fin l → Bool, ∃ z : Fin S,
        ∀ i : Fin l, balancedBit d (wordIdx (G z) ⟨i.1, lt_of_lt_of_le i.2 hl_le⟩) = a i := by
      intro a
      let p : Finset (Fin l) → ℕ → Fin d → Bool := fun T idx sym =>
        if h : idx < l then decide (⟨idx, h⟩ ∈ T ∧ balancedBit d sym ≠ a ⟨idx, h⟩) else false
      let sum2 : Finset (Fin l) → Word (Fin d) ℓ → ZMod 2 := fun T w =>
        ∑ i ∈ T, if balancedBit d (wordIdx w ⟨i.1, lt_of_lt_of_le i.2 hl_le⟩) ≠ a i then 1 else 0
      let fInd : Word (Fin d) ℓ → ℝ := fun w =>
        if ∀ i : Fin l, balancedBit d (wordIdx w ⟨i.1, lt_of_lt_of_le i.2 hl_le⟩) = a i then 1 else 0
      have hrun_T : ∀ (T : Finset (Fin l)) (w : Word (Fin d) ℓ),
          (run (seqProg (xorPermLayer (p T)) ℓ 0) ⟨0, by omega⟩ w = ⟨1, by omega⟩) ↔
            sum2 T w = 1 := by
        intro T w; rw [run_seqProg_xorPermLayer]
        have hsum : (∑ q : Fin (2 ^ ℓ), if p T q.1 (wordIdx w q) then (1 : ZMod 2) else 0) = sum2 T w := by
          have hsub : (∑ q : Fin (2 ^ ℓ), if p T q.1 (wordIdx w q) then (1 : ZMod 2) else 0) =
              ∑ q ∈ Finset.univ.filter (fun q : Fin (2 ^ ℓ) => q.1 < l),
                if p T q.1 (wordIdx w q) then (1 : ZMod 2) else 0 := by
            symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun q _ hnot => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
            simp [p, hnot]
          rw [hsub]
          have hnbij : (∑ q ∈ Finset.univ.filter (fun q : Fin (2 ^ ℓ) => q.1 < l),
                if p T q.1 (wordIdx w q) then (1 : ZMod 2) else 0) =
              ∑ i : Fin l, if i ∈ T ∧ balancedBit d (wordIdx w ⟨i.1, lt_of_lt_of_le i.2 hl_le⟩) ≠ a i
                then (1 : ZMod 2) else 0 :=
            (Finset.sum_nbij (fun i : Fin l => (⟨i.1, lt_of_lt_of_le i.2 hl_le⟩ : Fin (2 ^ ℓ)))
              (fun i _ => by simp [i.2])
              (fun i₁ _ i₂ _ h => Fin.ext (Fin.mk.inj h))
              (fun q hq => ⟨⟨q.1, (Finset.mem_filter.mp hq).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
              (fun i _ => by simp [p, i.2])).symm
          have heq : (∑ i : Fin l, if i ∈ T ∧ balancedBit d (wordIdx w ⟨i.1, lt_of_lt_of_le i.2 hl_le⟩) ≠ a i
                then (1 : ZMod 2) else 0) =
              ∑ i : Fin l, if i ∈ T then
                (if balancedBit d (wordIdx w ⟨i.1, lt_of_lt_of_le i.2 hl_le⟩) ≠ a i then (1 : ZMod 2) else 0)
              else 0 := Finset.sum_congr rfl fun i _ => by by_cases hi : i ∈ T <;> simp [hi]
          rw [hnbij, heq, ← Finset.sum_filter (s := Finset.univ) (p := fun i : Fin l => i ∈ T)]
          have hf : Finset.univ.filter (fun i : Fin l => i ∈ T) = T := by ext; simp
          rw [hf]
        rw [Fin.ext_iff, hsum]
        set s0 : ZMod 2 := sum2 T w
        rcases zmod2_cases s0 with hs | hs <;> rw [hs] <;> simp [ZMod.val_zero, ZMod.val_one]
      have hand : ∀ w : Word (Fin d) ℓ, fInd w =
          avg (fun T : Finset (Fin l) =>
            1 - 2 * (if run (seqProg (xorPermLayer (p T)) ℓ 0) ⟨0, by omega⟩ w = ⟨1, by omega⟩
              then (1 : ℝ) else 0)) := by
        intro w; simp_rw [hrun_T]
        by_cases hall : ∀ i : Fin l, balancedBit d (wordIdx w ⟨i.1, lt_of_lt_of_le i.2 hl_le⟩) = a i
        · have h0 : ∀ T : Finset (Fin l), sum2 T w = 0 := fun T =>
            Finset.sum_eq_zero fun i _ => by simp [hall i]
          simp [fInd, hall, h0, avg_const]
        · have hfalse : fInd w = 0 := by simp [fInd, hall]
          rw [hfalse]; push Not at hall; obtain ⟨i₀, hi₀⟩ := hall
          let flip : Finset (Fin l) ≃ Finset (Fin l) :=
            { toFun := fun T => if i₀ ∈ T then T.erase i₀ else insert i₀ T
              invFun := fun T => if i₀ ∈ T then T.erase i₀ else insert i₀ T
              left_inv := fun T => by by_cases h : i₀ ∈ T <;> simp [h]
              right_inv := fun T => by by_cases h : i₀ ∈ T <;> simp [h] }
          have hflip_sum : ∀ T : Finset (Fin l), sum2 (flip T) w = sum2 T w + 1 := fun T => by
            dsimp only [flip, Equiv.coe_fn_mk, sum2]
            by_cases h : i₀ ∈ T
            · simp only [h, ↓reduceIte]
              have hsplit := Finset.add_sum_erase T
                (fun i => if balancedBit d (wordIdx w ⟨i.1, lt_of_lt_of_le i.2 hl_le⟩) ≠ a i
                  then (1 : ZMod 2) else 0) h
              have hterm_i0 : (if balancedBit d (wordIdx w ⟨i₀.1, lt_of_lt_of_le i₀.2 hl_le⟩) ≠ a i₀
                  then (1 : ZMod 2) else 0) = 1 := by
                by_cases hc : balancedBit d (wordIdx w ⟨i₀.1, lt_of_lt_of_le i₀.2 hl_le⟩) ≠ a i₀
                · simp [hc]
                · exact absurd hi₀ hc
              rw [hterm_i0] at hsplit
              have h2z : (1 : ZMod 2) + 1 = 0 := by decide
              rw [← hsplit, add_comm 1 _, add_assoc, h2z, add_zero]
            · simp only [h, ↓reduceIte, Finset.sum_insert h, hi₀, ne_eq, not_false_eq_true]
              exact add_comm 1 _
          let g : Finset (Fin l) → ℝ := fun T => 1 - 2 * (if sum2 T w = 1 then (1 : ℝ) else 0)
          have hg_neg : ∀ T, g (flip T) = - g T := fun T => by
            dsimp only [g]; rw [hflip_sum T]
            set s0 : ZMod 2 := sum2 T w
            have h2z : (1 + 1 : ZMod 2) = 0 := by decide
            rcases zmod2_cases s0 with hs | hs <;> rw [hs] <;> simp [h2z] <;> norm_num
          have hsum_neg : ∑ T : Finset (Fin l), g T = - ∑ T : Finset (Fin l), g T :=
            calc ∑ T, g T = ∑ T, g (flip T) := (Equiv.sum_comp flip g).symm
              _ = ∑ T, (- g T) := Finset.sum_congr rfl fun T _ => hg_neg T
              _ = - ∑ T, g T := by rw [Finset.sum_neg_distrib]
          have hsum0 : ∑ T : Finset (Fin l), g T = 0 := by linarith
          symm; unfold avg; rw [hsum0, zero_div]
      have hdiff : |avg (fun z => fInd (G z)) - avg fInd| ≤ 2 * ε := by
        have heq_G : avg (fun z => fInd (G z)) = avg (fun T : Finset (Fin l) =>
            1 - 2 * avg (fun z =>
              if run (seqProg (xorPermLayer (p T)) ℓ 0) ⟨0, by omega⟩ (G z) = ⟨1, by omega⟩
              then (1 : ℝ) else 0)) := by
          simp_rw [hand]; rw [avg_comm]
          simp_rw [avg_sub, avg_const, avg_const_mul]
        have heq_U : avg fInd = avg (fun T : Finset (Fin l) =>
            1 - 2 * uniAccept (seqProg (xorPermLayer (p T)) ℓ 0) ⟨0, by omega⟩ {⟨1, by omega⟩}) := by
          rw [show avg fInd = avg (fun w => fInd w) from rfl]
          simp_rw [hand]; rw [avg_comm]
          simp_rw [avg_sub, avg_const, avg_const_mul]
          unfold uniAccept; simp_rw [Finset.mem_singleton]
        rw [heq_G, heq_U, ← avg_sub]
        refine (abs_avg_le _).trans ?_
        calc avg (fun T : Finset (Fin l) => |(1 - 2 * avg (fun z =>
                if run (seqProg (xorPermLayer (p T)) ℓ 0) ⟨0, by omega⟩ (G z) = ⟨1, by omega⟩
                then (1 : ℝ) else 0)) -
              (1 - 2 * uniAccept (seqProg (xorPermLayer (p T)) ℓ 0) ⟨0, by omega⟩ {⟨1, by omega⟩})|)
            ≤ avg (fun _ : Finset (Fin l) => 2 * ε) := avg_mono fun T => by
              have hb := hfools (seqProg (xorPermLayer (p T)) ℓ 0)
                (seqProg_isPermProg (xorPermLayer_isPermLayer (p T)) _ _) ⟨0, by omega⟩ ⟨1, by omega⟩
              rw [show (1 - 2 * _) - (1 - 2 * _) = -2 * (avg (fun z =>
                  if run (seqProg (xorPermLayer (p T)) ℓ 0) ⟨0, by omega⟩ (G z) = ⟨1, by omega⟩
                  then (1 : ℝ) else 0) -
                uniAccept (seqProg (xorPermLayer (p T)) ℓ 0) ⟨0, by omega⟩ {⟨1, by omega⟩}) by ring,
                abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
              linarith
          _ = 2 * ε := avg_const _
      have hU_ge : (1 / 3 : ℝ) ^ l ≤ avg fInd := by
        rw [← avg_equiv (wordPrefixSplit hl_le).symm fInd]
        have hrew : ∀ p : (Fin l → Fin d) × (Fin (2 ^ ℓ - l) → Fin d),
            fInd ((wordPrefixSplit hl_le).symm p) =
              ∏ i : Fin l, if balancedBit d (p.1 i) = a i then (1 : ℝ) else 0 := fun ⟨u, v⟩ => by
          have hcoord : ∀ i : Fin l, wordIdx ((wordPrefixSplit hl_le).symm (u, v))
              ⟨i.1, lt_of_lt_of_le i.2 hl_le⟩ = u i := fun i => by
            change wordIdx (wordJoin u v) ⟨i.1, lt_of_lt_of_le i.2 hl_le⟩ = u i
            simp [wordJoin, wordIdx_wordOfFn, i.2]
          dsimp only [fInd]; simp_rw [hcoord]
          by_cases h : ∀ i : Fin l, balancedBit d (u i) = a i
          · have hp1 : ∏ i : Fin l, (if balancedBit d (u i) = a i then (1 : ℝ) else 0) = 1 :=
              Finset.prod_eq_one fun i _ => by
                by_cases hc : balancedBit d (u i) = a i
                · simp [hc]
                · exact absurd (h i) hc
            have hif : (if ∀ i : Fin l, balancedBit d (u i) = a i then (1 : ℝ) else 0) = 1 := by
              by_cases hc : ∀ i : Fin l, balancedBit d (u i) = a i
              · simp [hc]
              · exact absurd h hc
            rw [hif, hp1]
          · simp only [h, ↓reduceIte]; push Not at h; obtain ⟨i₀, hi₀⟩ := h
            exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])).symm
        simp_rw [hrew, avg_prod]
        have hconst_v : ∀ u : Fin l → Fin d,
            avg (fun _ : Fin (2 ^ ℓ - l) → Fin d =>
              ∏ i : Fin l, if balancedBit d (u i) = a i then (1 : ℝ) else 0) =
              ∏ i : Fin l, if balancedBit d (u i) = a i then (1 : ℝ) else 0 := fun _ => avg_const _
        simp_rw [hconst_v]
        rw [avg_fin_pi_prod l (fun i (σ : Fin d) => if balancedBit d σ = a i then (1 : ℝ) else 0)]
        calc (1 / 3 : ℝ) ^ l = ∏ _i : Fin l, (1 / 3 : ℝ) := by simp
          _ ≤ ∏ i : Fin l, avg (fun σ : Fin d => if balancedBit d σ = a i then (1 : ℝ) else 0) :=
              Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun i _ =>
                (avg_balancedBit_bounds hd (a i)).1
      have h2eps_lt : 2 * ε < (1 / 3 : ℝ) ^ l := by
        have h1 : 1 / ((3 ^ l : ℕ) : ℝ) = (1 / 3 : ℝ) ^ l := by
          rw [Nat.cast_pow, Nat.cast_ofNat, one_div_pow]
        rw [← h1, lt_div_iff₀ (by positivity)]
        have := (lt_div_iff₀ (by positivity)).mp h3l_lt
        linarith
      have hpos_G : 0 < avg (fun z => fInd (G z)) := by linarith [(abs_le.mp hdiff).1]
      by_contra hnone; push Not at hnone
      have hzero : avg (fun z => fInd (G z)) = 0 := by
        convert avg_const (α := Fin S) (0 : ℝ) using 2
        ext z; dsimp only [fInd]; simp only [not_forall.mpr (hnone z), ↓reduceIte]
      linarith
    choose z hz using hmain
    have hsurj : Function.Surjective (fun x : Fin S => fun i : Fin l =>
        balancedBit d (wordIdx (G x) ⟨i.1, lt_of_lt_of_le i.2 hl_le⟩)) := fun a =>
      ⟨z a, funext (hz a)⟩
    have := Fintype.card_le_of_surjective _ hsurj
    simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using this
  have hpow2 : ((3 ^ l : ℕ) : ℝ) ≤ ((2 ^ l : ℕ) : ℝ) ^ 2 := by
    have : 3 ^ l ≤ 2 ^ l * 2 ^ l := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left (by norm_num) l
    exact_mod_cast (by simpa [sq] using this : 3 ^ l ≤ (2 ^ l) ^ 2)
  exact h1_6eps.trans (hpow2.trans (pow_le_pow_left₀ (by positivity) (by exact_mod_cast h2l_le_S) 2))

/-- Core arbitrary-PRG seed-length lower bound for `Proposition C.1`:
any `G : Fin S → Word (Fin d) ℓ` (`0 < S`) that `ε`-fools single-accept width-`2` permutation ROBPs
for `2 ^ (-(2 ^ ℓ : ℝ)) ≤ ε < 1 / 3` satisfies `log₂(2 ^ ℓ * d / ε) / 4 - 1 ≤ log₂ S`. -/
theorem propC1_prg_lower_bound {d ℓ S : ℕ} (hd : 2 ≤ d) (hℓ : 1 ≤ ℓ) (hS : 0 < S)
    (G : Fin S → Word (Fin d) ℓ) {ε : ℝ}
    (hε_lo : (2 : ℝ) ^ (-((2 ^ ℓ : ℕ) : ℝ)) ≤ ε) (hε_hi : ε < 1 / 3)
    (hfools : ∀ (P : Prog 2 (Fin d) ℓ), IsPermProg P → ∀ (s t : Fin 2),
      |avg (fun z => if run P s (G z) = t then (1 : ℝ) else 0) - uniAccept P s {t}| ≤ ε) :
    Real.logb 2 (((2 ^ ℓ : ℕ) : ℝ) * (d : ℝ) / ε) / 4 - 1 ≤ Real.logb 2 (S : ℝ) := by
  have hd_le_2S := propC1_deg_bound hd hS G (by linarith) hfools
  have h2pow_le_S := propC1_len_bound hd hS G hε_hi hfools
  have heps_le_S2 := propC1_eps_bound hd hℓ hS G hε_lo hε_hi hfools
  have hε0 : 0 < ε := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hε_lo
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hprod : ((2 ^ ℓ : ℕ) : ℝ) * (d : ℝ) / ε ≤ 12 * (S : ℝ) ^ 4 := by
    have h1 : (1 : ℝ) / ε ≤ 6 * (S : ℝ) ^ 2 := by
      have := (mul_le_mul_of_nonneg_left heps_le_S2 (by norm_num : (0 : ℝ) ≤ 6))
      have hmul : 6 * (1 / (6 * ε)) = 1 / ε := by field_simp [hε0.ne']
      linarith
    have h2 : ((2 ^ ℓ : ℕ) : ℝ) ≤ (S : ℝ) := by exact_mod_cast h2pow_le_S
    have h3 : (d : ℝ) ≤ 2 * (S : ℝ) := by exact_mod_cast hd_le_2S
    rw [div_eq_mul_one_div]
    calc ((2 ^ ℓ : ℕ) : ℝ) * (d : ℝ) * (1 / ε)
        ≤ (S : ℝ) * (2 * (S : ℝ)) * (6 * (S : ℝ) ^ 2) :=
          mul_le_mul (mul_le_mul h2 h3 (by positivity) hS_pos.le) h1 (by positivity) (by positivity)
      _ = 12 * (S : ℝ) ^ 4 := by ring
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hprod
  rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow] at hlog
  have hlog12 : Real.logb 2 12 ≤ 4 := by
    refine (Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num)
      (by norm_num : (12 : ℝ) ≤ ((2 ^ 4 : ℕ) : ℝ))).trans_eq (logb2_two_pow_nat 4)
  simp only [Nat.cast_ofNat] at hlog; linarith

/-- **Proposition C.1 (`hpv24_prop_C1`, General PRG & Spectral-Norm Seed Lower Bound `Ω(log(n d / ε))`):**
For every alphabet `d ≥ 2`, depth `ℓ ≥ 1` (`n = 2 ^ ℓ`), `2 ^ (-n) ≤ ε < 1 / 3`, and nonnegative
constraint `lam : Fin ℓ → ℝ`, if `INW(d, lam)` `ε`-fools width-`2` permutation ROBPs either in
total variation (`FoolsPermROBP`) OR in spectral norm (`FoolsPermROBPSpectral`), then
`log₂(n d / ε) / 4 - 1 ≤ sINW d ℓ lam`. -/
theorem hpv24_prop_C1 {d ℓ : ℕ} (hd : 2 ≤ d) (hℓ : 1 ≤ ℓ) {lam : Fin ℓ → ℝ}
    (hlam0 : ∀ i, 0 ≤ lam i) {ε : ℝ}
    (hε_lo : (2 : ℝ) ^ (-((2 ^ ℓ : ℕ) : ℝ)) ≤ ε) (hε_hi : ε < 1 / 3)
    (hfools : FoolsPermROBP d ℓ lam 2 ε ∨ FoolsPermROBPSpectral d ℓ lam 2 ε) :
    Real.logb 2 (((2 ^ ℓ : ℕ) : ℝ) * (d : ℝ) / ε) / 4 - 1 ≤ sINW d ℓ lam := by
  have hd_pos : 0 < d := by omega
  apply le_sINW_of_forall hd_pos hlam0
  intro T hT
  have hS_pos : 0 < T.seedCard := hd_pos.trans_le (T.d0_le_seedCardAt le_rfl)
  let eSeed : Fin T.seedCard ≃ Seed (Fin d) (extLab ℓ T.deg) ℓ :=
    (Fintype.equivFinOfCardEq (rfl : Fintype.card (Seed (Fin d) (extLab ℓ T.deg) ℓ) = T.seedCard)).symm
  refine (propC1_prg_lower_bound hd hℓ hS_pos (fun i => T.gen (eSeed i)) hε_lo hε_hi
    fun P hP s t => ?_).trans_eq rfl
  have hgen_eq : avg (fun z => if run P s (T.gen (eSeed z)) = t then (1 : ℝ) else 0) =
      T.genAccept P s {t} := by
    unfold INWGraphTower.genAccept
    simp only [Finset.mem_singleton]
    rw [avg_equiv eSeed (fun z => if run P s (T.gen z) = t then (1 : ℝ) else 0)]
  rw [hgen_eq]
  rcases hfools with hf | hspec
  · exact hf T hT P hP s {t}
  · have hmat := maxNormLe_of_specNormLe (hspec T hT P hP) s t
    have hgen_acc : T.genAccept P s {t} = (T.genMat P) s t := by
      rw [T.genAccept_eq_sum P s {t}, Finset.sum_singleton]
    have huni_acc : uniAccept P s {t} = (uniMat P) s t := by
      rw [show uniAccept P s {t} = ∑ j ∈ ({t} : Finset (Fin 2)), uniMat P s j from
        avg_accept_eq_sum P id s {t}, Finset.sum_singleton]
    rwa [hgen_acc, huni_acc, ← Matrix.sub_apply]

private def modAddLayer (d l b : ℕ) (hb : 0 < b) (idx : ℕ) : Layer b (Fin d) :=
  fun st a => if idx < l then ⟨(st.1 + a.1 * d ^ idx) % b, Nat.mod_lt _ hb⟩ else st

private theorem modAddLayer_isPermLayer (d l b : ℕ) (hb : 0 < b) (idx : ℕ) :
    IsPermLayer (modAddLayer d l b hb idx) := fun a => by
  by_cases h : idx < l
  · simpa [modAddLayer, h] using mod_add_bijective hb (a.1 * d ^ idx)
  · simp [modAddLayer, h]

private theorem stepFold_modAddLayer (d l b : ℕ) (hb : 0 < b) (f : ℕ → Fin d) :
    ∀ (len : ℕ) (st : Fin b),
      stepFold (modAddLayer d l b hb) 0 len st f =
        ⟨(st.1 + ∑ q : Fin len, if q.1 < l then (f q.1).1 * d ^ q.1 else 0) % b,
          Nat.mod_lt _ hb⟩
  | 0, st => by simp [stepFold, Nat.mod_eq_of_lt st.2]
  | len + 1, st => by
    dsimp only [stepFold]
    rw [stepFold_modAddLayer d l b hb f len st, zero_add]
    apply Fin.ext; dsimp only [modAddLayer]
    split_ifs with hlt <;> dsimp only
    · rw [Nat.mod_add_mod, Fin.sum_univ_castSucc]; simp [hlt, add_assoc]
    · rw [Fin.sum_univ_castSucc]; simp [hlt]

/-- Core arbitrary-PRG width lower bound (`Proposition C.2`):
if `2 ≤ d`, `1 ≤ ℓ`, `1 ≤ w ≤ d ^ (2 ^ ℓ)`, and `G : Fin S → Word (Fin d) ℓ` (`0 < S`) `(1/3)`-fools
width-`w` permutation ROBPs with arbitrary accept sets, then `log₂ w / 2 - 1 ≤ log₂ S`. -/
theorem propC2_prg_lower_bound {d ℓ w S : ℕ} (hd : 2 ≤ d) (_hℓ : 1 ≤ ℓ) (hw1 : 1 ≤ w)
    (hw_hi : w ≤ d ^ (2 ^ ℓ)) (hS : 0 < S) (G : Fin S → Word (Fin d) ℓ)
    (hfools : ∀ (P : Prog w (Fin d) ℓ), IsPermProg P → ∀ (s : Fin w) (acc : Finset (Fin w)),
      |avg (fun z => if run P s (G z) ∈ acc then (1 : ℝ) else 0) - uniAccept P s acc| ≤ 1 / 3) :
    Real.logb 2 (w : ℝ) / 2 - 1 ≤ Real.logb 2 (S : ℝ) := by
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hlogS_nn : 0 ≤ Real.logb 2 (S : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast hS)
  by_cases hw_lt : w < d
  · by_cases hw1_eq : w = 1
    · subst hw1_eq; simp; linarith
    · have hw2 : 2 ≤ w := by omega
      have hd_2S : d ≤ 2 * S := propC1_deg_bound hd hS G (by norm_num : (1 / 3 : ℝ) < 1 / 2)
        fun P hP s t => by
        let P' := padWidthProg hw2 P
        let s' : Fin w := ⟨s.1, lt_of_lt_of_le s.2 hw2⟩
        let t' : Fin w := ⟨t.1, lt_of_lt_of_le t.2 hw2⟩
        have hf := hfools P' (padWidthProg_isPermProg hw2 hP) s' {t'}
        have hrun_eq : ∀ u : Word (Fin d) ℓ, (run P' s' u ∈ ({t'} : Finset (Fin w))) ↔ run P s u = t :=
          fun u => by
            dsimp only [P', s']
            rw [run_padWidthProg_lt hw2 P s u, Finset.mem_singleton, Fin.ext_iff, Fin.ext_iff]
        have hU : uniAccept P' s' {t'} = uniAccept P s {t} := by
          unfold uniAccept; simp_rw [hrun_eq, Finset.mem_singleton]
        have hG : avg (fun z => if run P s (G z) = t then (1 : ℝ) else 0) =
            avg (fun z => if run P' s' (G z) ∈ ({t'} : Finset (Fin w)) then (1 : ℝ) else 0) := by
          congr 1; funext z; simp only [hrun_eq]
        rwa [hU, ← hG] at hf
      have hw_2S : (w : ℝ) ≤ 2 * (S : ℝ) := by exact_mod_cast (hw_lt.le.trans hd_2S)
      have hlog_w := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast hw1) hw_2S
      rw [Real.logb_mul (by norm_num) hS_pos.ne', Real.logb_self_eq_one (by norm_num)] at hlog_w
      have hnn : 0 ≤ Real.logb 2 (w : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast hw1)
      linarith
  · push Not at hw_lt
    let l := Nat.log d w
    have hl1 : 1 ≤ l := Nat.le_log_of_pow_le (by omega : 1 < d) (by simpa using hw_lt)
    let b := d ^ l
    have hb_pos : 0 < b := Nat.pow_pos (by omega)
    have hb_le_w : b ≤ w := Nat.pow_log_le_self d (by omega)
    have hl_le : l ≤ 2 ^ ℓ :=
      (Nat.pow_le_pow_iff_right (by omega : 1 < d)).mp (hb_le_w.trans hw_hi)
    have hd_pos : 0 < d := by omega
    haveI : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
    haveI : Nonempty (Fin S) := ⟨⟨0, hS⟩⟩
    let P_sub := seqProg (modAddLayer d l b hb_pos) ℓ 0
    let P := padWidthProg hb_le_w P_sub
    have hP : IsPermProg P := padWidthProg_isPermProg hb_le_w
      (seqProg_isPermProg (modAddLayer_isPermLayer d l b hb_pos) _ _)
    let prefOf : Word (Fin d) ℓ → Fin b := fun u => baseDEquiv d l hd_pos (wordPrefix hl_le u)
    have hrun : ∀ u : Word (Fin d) ℓ,
        run P ⟨0, hw1⟩ u = ⟨(prefOf u).1, lt_of_lt_of_le (prefOf u).2 hb_le_w⟩ := by
      intro u; dsimp only [P]
      change run (padWidthProg hb_le_w P_sub) ⟨(⟨0, hb_pos⟩ : Fin b).1, _⟩ u = _
      rw [run_padWidthProg_lt hb_le_w P_sub ⟨0, hb_pos⟩ u]
      apply Fin.ext; dsimp only
      have hfold : run P_sub ⟨0, hb_pos⟩ u = prefOf u := by
        rw [run_seqProg_eq_stepFold _ ℓ 0 u ⟨0, hb_pos⟩ (fun j =>
            if h : j < 2 ^ ℓ then wordIdx u ⟨j, h⟩ else wordIdx u ⟨0, Nat.two_pow_pos ℓ⟩)
            (fun j => by simp [j.2]),
          stepFold_modAddLayer]
        apply Fin.ext
        rw [zero_add]
        change (∑ q : Fin (2 ^ ℓ), if q.1 < l then (if h : q.1 < 2 ^ ℓ then wordIdx u ⟨q.1, h⟩
            else wordIdx u ⟨0, Nat.two_pow_pos ℓ⟩).1 * d ^ q.1 else 0) % b =
          evalBaseD d l (wordPrefix hl_le u)
        rw [evalBaseD_eq_sum]
        have hsum_eq : (∑ q : Fin (2 ^ ℓ), if q.1 < l then (if h : q.1 < 2 ^ ℓ then wordIdx u ⟨q.1, h⟩
            else wordIdx u ⟨0, Nat.two_pow_pos ℓ⟩).1 * d ^ q.1 else 0) =
            ∑ i : Fin l, (wordPrefix hl_le u i).1 * d ^ i.1 := by
          have hsub : (∑ q : Fin (2 ^ ℓ), if q.1 < l then
                (if h : q.1 < 2 ^ ℓ then wordIdx u ⟨q.1, h⟩ else wordIdx u ⟨0, Nat.two_pow_pos ℓ⟩).1 * d ^ q.1
                else 0) =
              ∑ q ∈ Finset.univ.filter (fun q : Fin (2 ^ ℓ) => q.1 < l), (wordIdx u q).1 * d ^ q.1 := by
            calc (∑ q : Fin (2 ^ ℓ), _)
                = ∑ q ∈ Finset.univ.filter (fun q : Fin (2 ^ ℓ) => q.1 < l),
                    (if q.1 < l then (if h : q.1 < 2 ^ ℓ then wordIdx u ⟨q.1, h⟩
                      else wordIdx u ⟨0, Nat.two_pow_pos ℓ⟩).1 * d ^ q.1 else 0) := by
                  symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun q _ hnot => ?_
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot; simp [hnot]
              _ = ∑ q ∈ Finset.univ.filter (fun q : Fin (2 ^ ℓ) => q.1 < l),
                    (wordIdx u q).1 * d ^ q.1 := by
                  refine Finset.sum_congr rfl fun q hq => ?_
                  have hql : q.1 < l := (Finset.mem_filter.mp hq).2
                  simp [hql, q.2]
          rw [hsub]
          exact (Finset.sum_nbij (fun i : Fin l => (⟨i.1, lt_of_lt_of_le i.2 hl_le⟩ : Fin (2 ^ ℓ)))
            (fun i _ => by simp [i.2])
            (fun i₁ _ i₂ _ h => Fin.ext (Fin.mk.inj h))
            (fun q hq => ⟨⟨q.1, (Finset.mem_filter.mp hq).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            (fun i _ => rfl)).symm
        rw [hsum_eq, ← evalBaseD_eq_sum, Nat.mod_eq_of_lt (evalBaseD_lt hd_pos l _)]
      rw [hfold]
    let img := Finset.univ.image fun z : Fin S => prefOf (G z)
    let acc : Finset (Fin w) := Finset.univ.filter fun t : Fin w =>
      ∃ h : t.1 < b, (⟨t.1, h⟩ : Fin b) ∉ img
    have hG0 : avg (fun z => if run P ⟨0, hw1⟩ (G z) ∈ acc then (1 : ℝ) else 0) = 0 := by
      convert avg_const (α := Fin S) (0 : ℝ) using 2
      ext z; rw [hrun (G z)]
      have hmem : prefOf (G z) ∈ img := Finset.mem_image_of_mem _ (Finset.mem_univ z)
      simp [acc, hmem]
    have hU : (1 : ℝ) - (img.card : ℝ) / (b : ℝ) ≤ uniAccept P ⟨0, hw1⟩ acc := by
      unfold uniAccept
      have hiff : ∀ u : Word (Fin d) ℓ, (run P ⟨0, hw1⟩ u ∈ acc) ↔ prefOf u ∉ img := fun u => by
        rw [hrun u]; simp [acc]
      simp_rw [hiff]
      rw [← avg_equiv (wordPrefixSplit hl_le).symm
        (fun u : Word (Fin d) ℓ => if prefOf u ∉ img then (1 : ℝ) else 0)]
      have hrew : ∀ p : (Fin l → Fin d) × (Fin (2 ^ ℓ - l) → Fin d),
          (prefOf ((wordPrefixSplit hl_le).symm p) ∉ img) ↔ (baseDEquiv d l hd_pos p.1 ∉ img) :=
        fun ⟨u, v⟩ => by
          have hu : wordPrefix hl_le ((wordPrefixSplit hl_le).symm (u, v)) = u :=
            congrArg Prod.fst ((wordPrefixSplit hl_le).apply_symm_apply (u, v))
          dsimp only [prefOf]; rw [hu]
      simp_rw [hrew, avg_prod]
      have hconst_v : ∀ u : Fin l → Fin d, avg (fun _ : Fin (2 ^ ℓ - l) → Fin d =>
          if baseDEquiv d l hd_pos u ∉ img then (1 : ℝ) else 0) =
          if baseDEquiv d l hd_pos u ∉ img then 1 else 0 := fun _ => avg_const _
      simp_rw [hconst_v]
      rw [avg_equiv (baseDEquiv d l hd_pos) (fun y : Fin b => if y ∉ img then (1 : ℝ) else 0)]
      have hcompl : (Finset.univ.filter fun y : Fin b => y ∉ img).card = b - img.card := by
        rw [show (Finset.univ.filter fun y : Fin b => y ∉ img) = Finset.univ \ img from by ext; simp,
          Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      unfold avg; rw [Finset.sum_boole, Fintype.card_fin, hcompl,
        Nat.cast_sub ((Finset.card_le_univ _).trans_eq (Fintype.card_fin b))]
      have hb_ne : (b : ℝ) ≠ 0 := by positivity
      rw [sub_div, div_self hb_ne]
    have hf := hfools P hP ⟨0, hw1⟩ acc
    rw [hG0, zero_sub, abs_neg,
      abs_of_nonneg (by unfold uniAccept; exact avg_nonneg fun _ => by split_ifs <;> norm_num)] at hf
    have hb_lt_2S : b < 2 * S := by
      have himg_S : img.card ≤ S := Finset.card_image_le.trans (by simp)
      by_contra hge; push Not at hge
      have h1 : (img.card : ℝ) / (b : ℝ) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by exact_mod_cast hb_pos)]
        have : 2 * (img.card : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 2 * img.card ≤ b)
        linarith
      linarith
    have hw_lt_b2 : w < b * b := by
      have h1 : w < d ^ (l + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < d) w
      have h2 : d ^ (l + 1) ≤ (d ^ l) ^ 2 := by
        rw [← pow_mul]; exact Nat.pow_le_pow_right hd_pos (by omega)
      have := h1.trans_le h2; simpa [sq, b] using this
    have hw_le_4S2 : (w : ℝ) ≤ 4 * (S : ℝ) ^ 2 := by
      exact_mod_cast (hw_lt_b2.le.trans (Nat.mul_le_mul hb_lt_2S.le hb_lt_2S.le)).trans_eq (by ring)
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast hw1) hw_le_4S2
    rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow,
      show (4 : ℝ) = ((2 ^ 2 : ℕ) : ℝ) by norm_num, logb2_two_pow_nat] at hlog
    simp only [Nat.cast_ofNat] at hlog; linarith

/-- **Proposition C.2 (`hpv24_prop_C2`, Width Lower Bound `Ω(log w)`):**
For every `d ≥ 2`, `ℓ ≥ 1`, `1 ≤ w ≤ d ^ (2 ^ ℓ)`, and nonnegative constraint `lam : Fin ℓ → ℝ`,
if `INW(d, lam)` `(1 / 3)`-fools width-`w` permutation ROBPs with arbitrary accept sets, then
`log₂ w / 2 - 1 ≤ sINW d ℓ lam`. -/
theorem hpv24_prop_C2 {d ℓ w : ℕ} (hd : 2 ≤ d) (hℓ : 1 ≤ ℓ) (hw1 : 1 ≤ w)
    (hw_hi : w ≤ d ^ (2 ^ ℓ)) {lam : Fin ℓ → ℝ} (hlam0 : ∀ i, 0 ≤ lam i)
    (hfools : FoolsPermROBP d ℓ lam w (1 / 3)) :
    Real.logb 2 (w : ℝ) / 2 - 1 ≤ sINW d ℓ lam := by
  have hd_pos : 0 < d := by omega
  apply le_sINW_of_forall hd_pos hlam0
  intro T hT
  have hS_pos : 0 < T.seedCard := hd_pos.trans_le (T.d0_le_seedCardAt le_rfl)
  let eSeed : Fin T.seedCard ≃ Seed (Fin d) (extLab ℓ T.deg) ℓ :=
    (Fintype.equivFinOfCardEq (rfl : Fintype.card (Seed (Fin d) (extLab ℓ T.deg) ℓ) = T.seedCard)).symm
  refine (propC2_prg_lower_bound hd hℓ hw1 hw_hi hS_pos (fun i => T.gen (eSeed i))
    fun P hP s acc => ?_).trans_eq rfl
  have hgen_eq : avg (fun z => if run P s (T.gen (eSeed z)) ∈ acc then (1 : ℝ) else 0) =
      T.genAccept P s acc := by
    unfold INWGraphTower.genAccept
    rw [avg_equiv eSeed (fun z => if run P s (T.gen z) ∈ acc then (1 : ℝ) else 0)]
  rw [hgen_eq]; exact hfools T hT P hP s acc

end AppendixC

end PNP.HPV24GeneralROBPsAndPRGLowerBounds
