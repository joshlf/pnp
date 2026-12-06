/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GJ78NumberProblemAndPseudoPolyCore
import PNP.JerabekModSqrtToFactoringReduction
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Signed Subset Sum and Small-Multiplier CRT Core for Manders–Adleman (1978)

This module develops the arithmetic and Chinese Remainder Theorem (CRT) infrastructure for the
Manders–Adleman (1978) polynomial-time reduction from `SUBSET-SUM` / Signed Subset Sum to bounded
Quadratic Congruences (`x² ≡ a [MOD b]`, `0 < x < c`) and Quadratic Diophantine Equations
(`α x² + β y = γ`).

## Contents

1. **Signed Subset Sum & Symmetry-Breaking Pad (`Section 1`):**
   - Defines `signInt`, `signedSum`, and `SignedSumYes`, proving exact equivalence with
     `GJ78StrongNP.SubsetSumYes` (`subsetSum_iff_signedSum`).
   - Defines the 3-coprime symmetry-breaking pad (`amPadDelta`, `amPaddedWeights`,
     `amPaddedTarget`), guaranteeing `1 ≤ t' ≤ W'`, `Nat.Coprime t' 3`, and
     `SignedSumYes ws t ↔ ∃ σ, signedSum ws' σ = t' ∨ signedSum ws' σ = -t'`
     (`signedSum_iff_padded_pm`).
2. **Constructive Distinct Odd Primes, Prime Powers, and Modular Inverses (`Section 2`):**
   - Uses Bertrand's postulate (`Nat.exists_prime_lt_and_le_two_mul`) to build a computable
     strictly increasing sequence of odd primes `oddPrimeSeq k` starting at `3` with
     `oddPrimeSeq k ≤ 3 * 2 ^ k`.
   - Defines `minExpAbove p B` (minimal `e ≥ 1` with `B < p ^ e` and `p ^ e ≤ p * (B + 1)`),
     computable modular inverse `modInv`, and two-modulus CRT combiner `crtPair`.
3. **Small-Multiplier CRT Basis & Unique Signed Lift (`Section 3`):**
   - Constructs `amModM = 3 ^ e₀ > 2 W'`, pairwise coprime odd prime-power sign moduli
     `q_j = p_j ^ e_j > 8 n' M`, product `K = ∏ q_j`, cofactors `K_j = K / q_j`,
     small multipliers `1 ≤ c_j < 2 M` with `¬ p_j ∣ c_j`, basis elements `amTheta ws' j = K_j * c_j`,
     and half-bound `amHalfBound ws' = ∑ θ_j`.
   - Proves `amTheta_small` (`4 * n' * θ_j < K`), `amHalfBound_small` (`4 * H < K`), the
     prime-power root characterization `sq_eq_Hsq_mod_primePow_iff` via
     `JerabekModSqrtToFactoringReduction.zmod_primePow_sq_eq_unit_sq`, the exact unique-lift lemma
     `signed_lift_unique` (`|x - s| ≤ 2 H < K → x = s`), and the `K - H` root-gap lemma
     `root_ge_K_sub_H_of_gt_H`.

## References

- Kenneth L. Manders and Leonard Adleman, *NP-Complete decision problems for binary quadratics*,
  J. Comput. Syst. Sci. 16(2):168–184, 1978, `doi:10.1016/0022-0000(78)90044-2`.
- Kenneth Manders and Leonard Adleman, *NP-complete decision problems for quadratic polynomials*,
  STOC 1976, pp. 23–29, `doi:10.1145/800113.803627`.
-/

namespace PNP.SignedSubsetSumCRTCore

open PNP.GJ78StrongNP
open PNP.JerabekModSqrtToFactoringReduction

/-! ## Section 1: Signed Subset Sum and Symmetry-Breaking 3-Coprime Pad -/

/-- Sign map `{false, true} → {-1, +1}` in `ℤ`. -/
def signInt (b : Bool) : Int :=
  if b then 1 else -1

/-- Signed linear combination `∑ i, signInt (σ i) * ws[i]` in `ℤ`. -/
def signedSum (ws : List Nat) (σ : Fin ws.length → Bool) : Int :=
  ∑ i : Fin ws.length, signInt (σ i) * (ws[i.1] : Int)

/-- Decision predicate for Signed Subset Sum: some sign assignment `σ ∈ {±1}^n` attains `t`. -/
def SignedSumYes (ws : List Nat) (t : Int) : Prop :=
  ∃ σ : Fin ws.length → Bool, signedSum ws σ = t

/-- Flipping every sign negates `signedSum`. -/
theorem signedSum_neg (ws : List Nat) (σ : Fin ws.length → Bool) :
    signedSum ws (fun i => !(σ i)) = -signedSum ws σ := by
  unfold signedSum
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases h : σ i <;> simp [h, signInt]

/-- Helper: integer cast of `ws.sum` equals `∑ i : Fin ws.length, (ws[i.1] : Int)`. -/
theorem int_list_sum_eq_fin_sum (ws : List Nat) :
    (ws.sum : Int) = ∑ i : Fin ws.length, (ws[i.1] : Int) := by
  have hnat : ws.sum = ∑ i : Fin ws.length, ws[i.1] := by
    induction ws with
    | nil => simp
    | cons w rest ih =>
        simp only [List.sum_cons, List.length_cons, Fin.sum_univ_succ, Fin.val_zero,
          List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ, ih]
  exact_mod_cast hnat

/-- Every signed sum lies in `[-ws.sum, ws.sum]`. -/
theorem signedSum_bounds (ws : List Nat) (σ : Fin ws.length → Bool) :
    -(ws.sum : Int) ≤ signedSum ws σ ∧ signedSum ws σ ≤ (ws.sum : Int) := by
  rw [int_list_sum_eq_fin_sum ws]
  unfold signedSum
  constructor
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    cases σ i
    · simp [signInt]
    · simp only [signInt, ↓reduceIte, one_mul]; omega
  · refine Finset.sum_le_sum fun i _ => ?_
    cases σ i
    · simp only [signInt, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul]; omega
    · simp [signInt]

/-- Out-of-range targets (`t < -W` or `W < t`) have no signed subset-sum solution. -/
theorem not_signedSumYes_of_out_of_range {ws : List Nat} {t : Int}
    (h : t < -(ws.sum : Int) ∨ (ws.sum : Int) < t) :
    ¬ SignedSumYes ws t := by
  rintro ⟨σ, hσ⟩
  have hb := signedSum_bounds ws σ
  omega

/-- Exact equivalence between `SUBSET-SUM` and Signed Subset Sum:
`SubsetSumYes ws T ↔ SignedSumYes ws (2 * T - ws.sum)`. -/
theorem subsetSum_iff_signedSum (ws : List Nat) (T : Nat) :
    SubsetSumYes ws T ↔ SignedSumYes ws (2 * (T : Int) - (ws.sum : Int)) := by
  have hsum : (ws.sum : Int) = ∑ i : Fin ws.length, (ws[i.1] : Int) :=
    int_list_sum_eq_fin_sum ws
  constructor
  · rintro ⟨S, hS⟩
    refine ⟨fun i => decide (i ∈ S), ?_⟩
    unfold signedSum
    have hsplit :
        (∑ i : Fin ws.length, signInt (decide (i ∈ S)) * (ws[i.1] : Int)) =
        (∑ i ∈ S, (ws[i.1] : Int)) - (∑ i ∈ Finset.univ \ S, (ws[i.1] : Int)) := by
      have h1 :
          (∑ i : Fin ws.length, signInt (decide (i ∈ S)) * (ws[i.1] : Int)) =
          (∑ i ∈ S, signInt (decide (i ∈ S)) * (ws[i.1] : Int)) +
          (∑ i ∈ Finset.univ \ S, signInt (decide (i ∈ S)) * (ws[i.1] : Int)) := by
        rw [add_comm, Finset.sum_sdiff (Finset.subset_univ S)]
      rw [h1]
      have hA : ∑ i ∈ S, signInt (decide (i ∈ S)) * (ws[i.1] : Int) =
          ∑ i ∈ S, (ws[i.1] : Int) :=
        Finset.sum_congr rfl fun i hi => by simp [signInt, hi]
      have hB : ∑ i ∈ Finset.univ \ S, signInt (decide (i ∈ S)) * (ws[i.1] : Int) =
          -(∑ i ∈ Finset.univ \ S, (ws[i.1] : Int)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hni : i ∉ S := (Finset.mem_sdiff.mp hi).2
        simp [signInt, hni]
      rw [hA, hB]; ring
    have htot : (∑ i ∈ S, (ws[i.1] : Int)) + (∑ i ∈ Finset.univ \ S, (ws[i.1] : Int)) =
        (ws.sum : Int) := by
      rw [add_comm, Finset.sum_sdiff (Finset.subset_univ S), hsum]
    have hSin : (∑ i ∈ S, (ws[i.1] : Int)) = (T : Int) := by
      have hS' : (∑ i ∈ S, ws[i.1]) = T := by simpa using hS
      exact_mod_cast hS'
    linarith
  · rintro ⟨σ, hσ⟩
    let S : Finset (Fin ws.length) := Finset.univ.filter (fun i => σ i = true)
    have hsplit :
        signedSum ws σ =
        (∑ i ∈ S, (ws[i.1] : Int)) - (∑ i ∈ Finset.univ \ S, (ws[i.1] : Int)) := by
      unfold signedSum
      have h1 :
          (∑ i : Fin ws.length, signInt (σ i) * (ws[i.1] : Int)) =
          (∑ i ∈ S, signInt (σ i) * (ws[i.1] : Int)) +
          (∑ i ∈ Finset.univ \ S, signInt (σ i) * (ws[i.1] : Int)) := by
        rw [add_comm, Finset.sum_sdiff (Finset.subset_univ S)]
      rw [h1]
      have hA : ∑ i ∈ S, signInt (σ i) * (ws[i.1] : Int) =
          ∑ i ∈ S, (ws[i.1] : Int) :=
        Finset.sum_congr rfl fun i hi => by
          have ht : σ i = true := (Finset.mem_filter.mp hi).2
          simp [signInt, ht]
      have hB : ∑ i ∈ Finset.univ \ S, signInt (σ i) * (ws[i.1] : Int) =
          -(∑ i ∈ Finset.univ \ S, (ws[i.1] : Int)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hni : i ∉ S := (Finset.mem_sdiff.mp hi).2
        have hf : σ i = false := by
          cases h : σ i
          · rfl
          · exfalso; exact hni (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
        simp [signInt, hf]
      rw [hA, hB]; ring
    have htot : (∑ i ∈ S, (ws[i.1] : Int)) + (∑ i ∈ Finset.univ \ S, (ws[i.1] : Int)) =
        (ws.sum : Int) := by
      rw [add_comm, Finset.sum_sdiff (Finset.subset_univ S), hsum]
    have hS_int : (∑ i ∈ S, (ws[i.1] : Int)) = (T : Int) := by linarith
    refine ⟨S, ?_⟩
    have hS_nat : (∑ i ∈ S, ws[i.1]) = T := by exact_mod_cast hS_int
    simpa using hS_nat

/-- Symmetry-breaking 3-coprime pad weight `D ∈ {ws.sum + 1, ws.sum + 2}` chosen so that
`3 ∤ (t + D)` whenever `-ws.sum ≤ t ≤ ws.sum`. -/
def amPadDelta (ws : List Nat) (t : Int) : Nat :=
  let t0 := (t + ((ws.sum + 1 : Nat) : Int)).toNat
  if t0 % 3 = 0 then ws.sum + 2 else ws.sum + 1

/-- Padded weight list `ws ++ [amPadDelta ws t]`. -/
def amPaddedWeights (ws : List Nat) (t : Int) : List Nat :=
  ws ++ [amPadDelta ws t]

/-- Positive shifted target `(t + amPadDelta ws t).toNat`. -/
def amPaddedTarget (ws : List Nat) (t : Int) : Nat :=
  (t + (amPadDelta ws t : Int)).toNat

/-- Basic arithmetic invariants of the symmetry-breaking 3-coprime pad when `-ws.sum ≤ t ≤ ws.sum`. -/
theorem amPad_invariants {ws : List Nat} {t : Int}
    (hlo : -(ws.sum : Int) ≤ t) (hhi : t ≤ (ws.sum : Int)) :
    ws.sum < amPadDelta ws t ∧
    amPadDelta ws t ≤ ws.sum + 2 ∧
    ((amPaddedTarget ws t : Nat) : Int) = t + (amPadDelta ws t : Int) ∧
    1 ≤ amPaddedTarget ws t ∧
    amPaddedTarget ws t ≤ (amPaddedWeights ws t).sum ∧
    Nat.Coprime (amPaddedTarget ws t) 3 := by
  have hsum : (amPaddedWeights ws t).sum = ws.sum + amPadDelta ws t := by
    simp [amPaddedWeights]
  rw [hsum]
  dsimp only [amPadDelta, amPaddedTarget]
  set t0 : Nat := (t + ((ws.sum + 1 : Nat) : Int)).toNat
  have ht0_eq : (t0 : Int) = t + ((ws.sum + 1 : Nat) : Int) := by
    have hnn : 0 ≤ t + ((ws.sum + 1 : Nat) : Int) := by omega
    exact Int.toNat_of_nonneg hnn
  split_ifs with hmod
  · have ht_eq : ((t + ((ws.sum + 2 : Nat) : Int)).toNat : Int) =
        t + ((ws.sum + 2 : Nat) : Int) := by
      have hnn : 0 ≤ t + ((ws.sum + 2 : Nat) : Int) := by omega
      exact Int.toNat_of_nonneg hnn
    have ht_nat : (t + ((ws.sum + 2 : Nat) : Int)).toNat = t0 + 1 := by omega
    refine ⟨by omega, by omega, ht_eq, by omega, by omega, ?_⟩
    rw [ht_nat]
    exact (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).symm
  · refine ⟨by omega, by omega, ht0_eq, by omega, by omega, ?_⟩
    exact (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).symm

/-- Splitting `signedSum (ws ++ [D]) σ` into the head `ws` and the final pad entry `D`. -/
theorem signedSum_append_singleton (ws : List Nat) (D : Nat)
    (σ : Fin (ws ++ [D]).length → Bool) :
    signedSum (ws ++ [D]) σ =
      signedSum ws (fun i => σ ⟨i.1, Nat.lt_trans i.2 (by simp)⟩) +
        signInt (σ ⟨ws.length, by simp⟩) * (D : Int) := by
  have hlen : (ws ++ [D]).length = ws.length + 1 := by simp
  unfold signedSum
  have hsumEq :
      (∑ i : Fin (ws ++ [D]).length, signInt (σ i) * ((ws ++ [D])[i.1] : Int)) =
      ∑ j : Fin (ws.length + 1),
        signInt (σ (finCongr hlen.symm j)) * ((ws ++ [D])[(finCongr hlen.symm j).1] : Int) := by
    refine Finset.sum_equiv (finCongr hlen) (fun _ => by simp) fun i _ => ?_
    simp
  rw [hsumEq, Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hlt : i.1 < ws.length := i.2
    congr 1
    simp [List.getElem_append_left hlt]
  · congr 1
    simp

/-- **Symmetry-Breaking Pad Equivalence (`signedSum_iff_padded_pm`):**
When `-ws.sum ≤ t ≤ ws.sum`, `SignedSumYes ws t` holds iff the padded instance attains either
`+t'` or `-t'`. -/
theorem signedSum_iff_padded_pm {ws : List Nat} {t : Int}
    (hlo : -(ws.sum : Int) ≤ t) (hhi : t ≤ (ws.sum : Int)) :
    SignedSumYes ws t ↔
      ∃ σ : Fin (amPaddedWeights ws t).length → Bool,
        signedSum (amPaddedWeights ws t) σ = (amPaddedTarget ws t : Int) ∨
        signedSum (amPaddedWeights ws t) σ = -(amPaddedTarget ws t : Int) := by
  have hinv := amPad_invariants hlo hhi
  set D := amPadDelta ws t
  set t' := amPaddedTarget ws t
  change SignedSumYes ws t ↔
    ∃ σ : Fin (ws ++ [D]).length → Bool,
      signedSum (ws ++ [D]) σ = (t' : Int) ∨ signedSum (ws ++ [D]) σ = -(t' : Int)
  constructor
  · rintro ⟨σ, hσ⟩
    let σ' : Fin (ws ++ [D]).length → Bool := fun i =>
      if h : i.1 < ws.length then σ ⟨i.1, h⟩ else true
    refine ⟨σ', Or.inl ?_⟩
    rw [signedSum_append_singleton]
    have hhead : (fun i : Fin ws.length => σ' ⟨i.1, Nat.lt_trans i.2 (by simp)⟩) = σ := by
      funext i; simp [σ', i.2]
    have hlast : σ' ⟨ws.length, by simp⟩ = true := by simp [σ']
    rw [hhead, hlast, hσ]
    simp only [signInt, ↓reduceIte, one_mul]
    linarith [hinv.2.2.1]
  · rintro ⟨σ', hσ'⟩
    rw [signedSum_append_singleton] at hσ'
    let σ : Fin ws.length → Bool := fun i => σ' ⟨i.1, Nat.lt_trans i.2 (by simp)⟩
    have hb := signedSum_bounds ws σ
    change -(ws.sum : Int) ≤ signedSum ws (fun i => σ' ⟨i.1, Nat.lt_trans i.2 (by simp)⟩) ∧
      signedSum ws (fun i => σ' ⟨i.1, Nat.lt_trans i.2 (by simp)⟩) ≤ (ws.sum : Int) at hb
    have hDgt : (ws.sum : Int) < (D : Int) := by exact_mod_cast hinv.1
    have ht'pos : (1 : Int) ≤ (t' : Int) := by exact_mod_cast hinv.2.2.2.1
    have ht'eq : (t' : Int) = t + (D : Int) := hinv.2.2.1
    cases hlast : σ' ⟨ws.length, by simp⟩
    · simp only [hlast, signInt, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul] at hσ'
      rcases hσ' with hpos | hneg
      · omega
      · refine ⟨fun i => !(σ i), ?_⟩
        rw [signedSum_neg]
        change -(signedSum ws (fun i => σ' ⟨i.1, Nat.lt_trans i.2 (by simp)⟩)) = t
        omega
    · simp only [hlast, signInt, ↓reduceIte, one_mul] at hσ'
      rcases hσ' with hpos | hneg
      · exact ⟨σ, by
          change signedSum ws (fun i => σ' ⟨i.1, Nat.lt_trans i.2 (by simp)⟩) = t; omega⟩
      · omega

/-! ## Section 2: Constructive Odd Primes, Prime Powers, and Modular Inverses -/

/-- Fuel-bounded trial-division primality check: tests whether any `d` with `d * d ≤ n` in
`[d, d + fuel)` divides `n`. -/
def hasDivisorFrom (n d : Nat) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
      if n < d * d then false
      else if n % d = 0 then true
      else hasDivisorFrom n (d + 1) fuel

/-- Structurally recursive Boolean primality test, enabling fast kernel `decide` reduction. -/
def isPrimeBool (n : Nat) : Bool :=
  decide (2 ≤ n) && !hasDivisorFrom n 2 n

/-- Exact characterization of `hasDivisorFrom n d fuel = true`. -/
theorem hasDivisorFrom_eq_true_iff (n : Nat) :
    ∀ (fuel d : Nat),
      hasDivisorFrom n d fuel = true ↔
        ∃ k, d ≤ k ∧ k < d + fuel ∧ k * k ≤ n ∧ k ∣ n
  | 0, d => by
      simp only [hasDivisorFrom, Bool.false_eq_true, false_iff, not_exists]
      intro k h; omega
  | fuel + 1, d => by
      unfold hasDivisorFrom
      split_ifs with hlt hmod
      · simp only [false_iff, not_exists]
        intro k ⟨hdk, _, hkk, _⟩
        have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
        omega
      · simp only [true_iff]
        exact ⟨d, le_refl d, by omega, by omega, Nat.dvd_of_mod_eq_zero hmod⟩
      · rw [hasDivisorFrom_eq_true_iff n fuel (d + 1)]
        constructor
        · rintro ⟨k, h1, h2, h3, h4⟩
          exact ⟨k, by omega, by omega, h3, h4⟩
        · rintro ⟨k, h1, h2, h3, h4⟩
          have hne : k ≠ d := by
            intro heq; subst heq
            exact hmod (Nat.mod_eq_zero_of_dvd h4)
          exact ⟨k, by omega, by omega, h3, h4⟩

/-- `isPrimeBool n = true` iff `n.Prime`. -/
theorem isPrimeBool_iff (n : Nat) : isPrimeBool n = true ↔ n.Prime := by
  unfold isPrimeBool
  rw [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    ← Bool.not_eq_true, hasDivisorFrom_eq_true_iff]
  constructor
  · rintro ⟨h2, hno⟩
    rw [Nat.prime_def]
    refine ⟨h2, fun d hd => ?_⟩
    by_cases h1 : d = 1
    · exact Or.inl h1
    · by_cases hn : d = n
      · exact Or.inr hn
      · exfalso
        have hd_ge : 2 ≤ d := by
          have := Nat.pos_of_dvd_of_pos hd (by omega)
          omega
        rcases hd with ⟨q, hq⟩
        have hq_ge : 2 ≤ q := by
          by_contra hqlt
          have hq01 : q = 0 ∨ q = 1 := by omega
          rcases hq01 with rfl | rfl <;> omega
        have hd_lt : d < n := by nlinarith
        have hq_lt : q < n := by nlinarith
        by_cases hle : d ≤ q
        · exact hno ⟨d, hd_ge, by omega, by nlinarith, ⟨q, hq⟩⟩
        · exact hno ⟨q, hq_ge, by omega, by nlinarith, ⟨d, by linarith⟩⟩
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    rintro ⟨k, hk2, _, hkk, hdvd⟩
    rcases hp.eq_one_or_self_of_dvd k hdvd with rfl | rfl
    · omega
    · nlinarith

/-- Linear scan for the first prime in `[lo, lo + fuel)` (structurally recursive). -/
def findPrimeFrom (lo : Nat) : Nat → Nat
  | 0 => lo
  | fuel + 1 => if isPrimeBool lo then lo else findPrimeFrom (lo + 1) fuel

/-- Whenever a prime lies in `[lo, lo + fuel)`, `findPrimeFrom lo fuel` returns one in that range. -/
theorem findPrimeFrom_spec :
    ∀ (fuel lo : Nat),
      (∃ p, lo ≤ p ∧ p < lo + fuel ∧ p.Prime) →
      lo ≤ findPrimeFrom lo fuel ∧ findPrimeFrom lo fuel < lo + fuel ∧
      (findPrimeFrom lo fuel).Prime
  | 0, lo, ⟨p, h1, h2, _⟩ => by omega
  | fuel + 1, lo, ⟨p, h1, h2, hp⟩ => by
      unfold findPrimeFrom
      split_ifs with hlo
      · exact ⟨Nat.le_refl lo, by omega, (isPrimeBool_iff lo).mp hlo⟩
      · have hnotp : ¬ lo.Prime := fun h => hlo ((isPrimeBool_iff lo).mpr h)
        have hne : p ≠ lo := fun heq => hnotp (heq ▸ hp)
        have hrec := findPrimeFrom_spec fuel (lo + 1) ⟨p, by omega, by omega, hp⟩
        exact ⟨by omega, by omega, hrec.2.2⟩

/-- Smallest prime strictly greater than `m` (bounded by `2 * m` for `m ≥ 1` via Bertrand's
postulate). -/
def nextPrime (m : Nat) : Nat :=
  findPrimeFrom (m + 1) m

/-- For every `m ≥ 1`, `nextPrime m` is a prime in `(m, 2 * m]`. -/
theorem nextPrime_spec {m : Nat} (hm : 1 ≤ m) :
    m < nextPrime m ∧ nextPrime m ≤ 2 * m ∧ (nextPrime m).Prime := by
  unfold nextPrime
  obtain ⟨p, hp, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  have hspec := findPrimeFrom_spec m (m + 1) ⟨p, by omega, by omega, hp⟩
  exact ⟨by omega, by omega, hspec.2.2⟩

/-- Computable strictly increasing sequence of odd primes: `3, 5, 7, 11, ...`. -/
def oddPrimeSeq : Nat → Nat
  | 0 => 3
  | k + 1 => nextPrime (oddPrimeSeq k)

/-- Every entry `oddPrimeSeq k` is a prime `≥ 3` and at most `3 * 2 ^ k`. -/
theorem oddPrimeSeq_spec :
    ∀ k : Nat, 3 ≤ oddPrimeSeq k ∧ (oddPrimeSeq k).Prime ∧ oddPrimeSeq k ≤ 3 * 2 ^ k
  | 0 => ⟨by decide, Nat.prime_three, by decide⟩
  | k + 1 => by
      dsimp only [oddPrimeSeq]
      have ih := oddPrimeSeq_spec k
      have hnp := nextPrime_spec (m := oddPrimeSeq k) (by omega)
      refine ⟨by omega, hnp.2.2, ?_⟩
      have hpow : 3 * 2 ^ (k + 1) = 2 * (3 * 2 ^ k) := by ring
      omega

/-- `oddPrimeSeq` is strictly increasing. -/
theorem oddPrimeSeq_strictMono : StrictMono oddPrimeSeq := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  have ih := oddPrimeSeq_spec k
  exact (nextPrime_spec (m := oddPrimeSeq k) (by omega)).1

/-- Every entry `oddPrimeSeq k` is an odd prime (`≠ 2`). -/
theorem oddPrimeSeq_ne_two (k : Nat) : oddPrimeSeq k ≠ 2 := by
  have := (oddPrimeSeq_spec k).1
  omega

/-- Fuel-bounded search for the minimal exponent `e ≥ 1` with `B < p ^ e`. -/
def minExpAboveAux (p B e cur : Nat) : Nat → Nat
  | 0 => e
  | fuel + 1 => if B < cur then e else minExpAboveAux p B (e + 1) (cur * p) fuel

/-- Minimal exponent `e ≥ 1` such that `B < p ^ e`, computed in `O(log B)` steps. -/
def minExpAbove (p B : Nat) : Nat :=
  minExpAboveAux p B 1 p (Nat.log2 B + 1)

/-- Invariant for `minExpAboveAux`: when `B < p ^ (e + fuel)`, the returned exponent `e'`
satisfies `e ≤ e'`, `B < p ^ e'`, and `e' = e ∨ p ^ (e' - 1) ≤ B`. -/
theorem minExpAboveAux_spec {p B : Nat} (hp : 2 ≤ p) :
    ∀ (fuel e : Nat),
      B < p ^ (e + fuel) →
      let e' := minExpAboveAux p B e (p ^ e) fuel
      e ≤ e' ∧ B < p ^ e' ∧ (e' = e ∨ p ^ (e' - 1) ≤ B)
  | 0, e, hlt => by
      dsimp only [minExpAboveAux]
      rw [Nat.add_zero] at hlt
      exact ⟨Nat.le_refl e, hlt, Or.inl rfl⟩
  | fuel + 1, e, hlt => by
      simp only [minExpAboveAux]
      split_ifs with hB
      · exact ⟨Nat.le_refl e, hB, Or.inl rfl⟩
      · have hpow : p ^ e * p = p ^ (e + 1) := (pow_succ p e).symm
        rw [hpow]
        have hlt' : B < p ^ ((e + 1) + fuel) := by
          have : e + 1 + fuel = e + (fuel + 1) := by omega
          rwa [this]
        have ih := minExpAboveAux_spec hp fuel (e + 1) hlt'
        refine ⟨by omega, ih.2.1, Or.inr ?_⟩
        rcases ih.2.2 with heq | hle
        · rw [heq]; simp only [Nat.add_sub_cancel]; omega
        · exact hle

/-- Specification of `minExpAbove p B` for `p ≥ 2`: `1 ≤ e`, `B < p ^ e`, and
`p ^ e ≤ p * (B + 1)`. -/
theorem minExpAbove_spec {p B : Nat} (hp : 2 ≤ p) :
    let e := minExpAbove p B
    1 ≤ e ∧ B < p ^ e ∧ p ^ e ≤ p * (B + 1) := by
  have h2pow : B < 2 ^ (Nat.log2 B + 1) := by
    by_cases hB : B = 0
    · subst hB; decide
    · exact Nat.lt_log2_self
  have hppow : B < p ^ (1 + (Nat.log2 B + 1)) := by
    have h1 : 2 ^ (Nat.log2 B + 1) ≤ p ^ (Nat.log2 B + 1) :=
      Nat.pow_le_pow_left hp _
    have h2 : p ^ (Nat.log2 B + 1) ≤ p ^ (1 + (Nat.log2 B + 1)) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have haux := minExpAboveAux_spec hp (Nat.log2 B + 1) 1 hppow
  simp only [pow_one] at haux
  refine ⟨haux.1, haux.2.1, ?_⟩
  rcases haux.2.2 with heq | hle
  · have h1 : minExpAbove p B = 1 := heq
    rw [h1, pow_one]
    exact Nat.le_mul_of_pos_right p (Nat.succ_pos B)
  · have hpos : 1 ≤ minExpAbove p B := haux.1
    have hsplit : p ^ minExpAbove p B = p * p ^ (minExpAbove p B - 1) := by
      have : minExpAbove p B = (minExpAbove p B - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ, mul_comm]
    rw [hsplit]
    exact Nat.mul_le_mul_left p (Nat.le_trans hle (Nat.le_succ B))

/-- Fuel-bounded structurally recursive extended Euclidean algorithm, returning `(u, v) : ℤ × ℤ`
satisfying `a * u + b * v = gcd a b` whenever `fuel ≥ 2 * (Nat.log2 b + 1) + 2`. -/
def extGcdFuel : Nat → Nat → Nat → Int × Int
  | 0, _, _ => (1, 0)
  | fuel + 1, a, b =>
      if b = 0 then (1, 0)
      else
        let p := extGcdFuel fuel b (a % b)
        (p.2, p.1 - ((a / b : Nat) : Int) * p.2)

/-- Two-step remainder halving: whenever `0 < b` and `0 < a % b`, `2 * (b % (a % b)) < b`. -/
theorem two_mul_mod_lt {x y : Nat} (hy : 0 < y) (hyx : y ≤ x) : 2 * (x % y) < x := by
  by_cases h2 : 2 * y ≤ x
  · have := Nat.mod_lt x hy; omega
  · have hmod : x % y = x - y := by
      have hq : x / y = 1 := by
        have h1 : 1 ≤ x / y := (Nat.le_div_iff_mul_le hy).mpr (by omega)
        have h2' : x / y < 2 := (Nat.div_lt_iff_lt_mul hy).mpr (by omega)
        omega
      have hdiv := Nat.div_add_mod x y
      rw [hq, Nat.mul_one] at hdiv
      omega
    omega

/-- Correctness of `extGcdFuel`: whenever `b < 2 ^ k` and `2 * k + 1 ≤ fuel`, the returned
Bézout pair `(u, v)` satisfies `(a : Int) * u + (b : Int) * v = (Nat.gcd a b : Int)`. -/
theorem extGcdFuel_spec :
    ∀ (k fuel a b : Nat),
      b < 2 ^ k → 2 * k + 1 ≤ fuel →
      (a : Int) * (extGcdFuel fuel a b).1 + (b : Int) * (extGcdFuel fuel a b).2 =
        (Nat.gcd a b : Int)
  | 0, fuel, a, b, hlt, hfuel => by
      have hb0 : b = 0 := by simp at hlt; omega
      subst hb0
      cases fuel with
      | zero => omega
      | succ fuel' => simp [extGcdFuel]
  | k + 1, fuel, a, b, hlt, hfuel => by
      cases fuel with
      | zero => omega
      | succ fuel' =>
          unfold extGcdFuel
          split_ifs with hb0
          · subst hb0; simp
          · cases fuel' with
            | zero => omega
            | succ fuel'' =>
                have hbpos : 0 < b := Nat.pos_of_ne_zero hb0
                have hbez_step : ∀ (u v : Int),
                    (b : Int) * u + ((a % b : Nat) : Int) * v = (Nat.gcd b (a % b) : Int) →
                    (a : Int) * v + (b : Int) * (u - ((a / b : Nat) : Int) * v) =
                      (Nat.gcd a b : Int) := by
                  intro u v huv
                  have hdiv : (a : Int) = (b : Int) * ((a / b : Nat) : Int) + ((a % b : Nat) : Int) := by
                    exact_mod_cast (Nat.div_add_mod a b).symm
                  have hgcd : Nat.gcd a b = Nat.gcd b (a % b) := by
                    rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
                  rw [hgcd, ← huv, hdiv]
                  ring
                apply hbez_step
                by_cases hrem0 : a % b = 0
                · simp [extGcdFuel, hrem0]
                · have hrpos : 0 < a % b := Nat.pos_of_ne_zero hrem0
                  have hrlt : a % b < b := Nat.mod_lt a hbpos
                  have hhalf : 2 * (b % (a % b)) < b := two_mul_mod_lt hrpos (le_of_lt hrlt)
                  have hb'lt : b % (a % b) < 2 ^ k := by
                    have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
                    omega
                  have ih := extGcdFuel_spec k fuel'' (a % b) (b % (a % b)) hb'lt (by omega)
                  unfold extGcdFuel
                  simp only [hrem0, ↓reduceIte]
                  have hdiv2 : (b : Int) =
                      ((a % b : Nat) : Int) * ((b / (a % b) : Nat) : Int) +
                        ((b % (a % b) : Nat) : Int) := by
                    exact_mod_cast (Nat.div_add_mod b (a % b)).symm
                  have hgcd2 : Nat.gcd b (a % b) = Nat.gcd (a % b) (b % (a % b)) := by
                    rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
                  rw [hgcd2, ← ih, hdiv2]
                  ring

/-- Computable structurally recursive modular inverse of `x` modulo `m`. -/
def modInv (x m : Nat) : Nat :=
  ((extGcdFuel (2 * (Nat.log2 m + 1) + 1) x m).1 % (m : Int)).toNat

/-- Whenever `Nat.Coprime x m` and `0 < m`, `modInv x m < m` and `x * modInv x m ≡ 1 [MOD m]`. -/
theorem modInv_spec {x m : Nat} (hcop : Nat.Coprime x m) (hm : 0 < m) :
    modInv x m < m ∧ x * modInv x m ≡ 1 [MOD m] := by
  have hm0 : (m : Int) ≠ 0 := Int.ofNat_ne_zero.mpr hm.ne'
  set k := Nat.log2 m + 1
  set fuel := 2 * k + 1
  have hmlt : m < 2 ^ k := Nat.lt_log2_self
  have hbez := extGcdFuel_spec k fuel x m hmlt (le_refl fuel)
  rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
  set u := (extGcdFuel fuel x m).1
  set v := (extGcdFuel fuel x m).2
  have hnn : 0 ≤ u % (m : Int) := Int.emod_nonneg _ hm0
  have hlt_int : u % (m : Int) < (m : Int) :=
    Int.emod_lt_of_pos _ (Int.natCast_pos.mpr hm)
  have hcast : ((modInv x m : Nat) : Int) = u % (m : Int) :=
    Int.toNat_of_nonneg hnn
  refine ⟨by omega, ?_⟩
  rw [← Int.natCast_modEq_iff]
  push_cast
  rw [hcast]
  have hrem : (x : Int) * (u % (m : Int)) ≡ (x : Int) * u [ZMOD (m : Int)] :=
    Int.ModEq.mul_left (x : Int) (Int.mod_modEq u (m : Int))
  have h1 : (x : Int) * u ≡ 1 [ZMOD (m : Int)] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨v, ?_⟩
    linarith
  exact hrem.trans h1

/-- Computable two-modulus Chinese Remainder Theorem combiner producing a residue `< m₁ * m₂`
congruent to `r₁` modulo `m₁` and `r₂` modulo `m₂` whenever `Nat.Coprime m₁ m₂`. -/
def crtPair (m₁ m₂ r₁ r₂ : Nat) : Nat :=
  (r₁ * m₂ * modInv m₂ m₁ + r₂ * m₁ * modInv m₁ m₂) % (m₁ * m₂)

/-- Correctness of `crtPair` for coprime positive moduli `m₁, m₂`. -/
theorem crtPair_spec {m₁ m₂ r₁ r₂ : Nat} (hcop : Nat.Coprime m₁ m₂)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    crtPair m₁ m₂ r₁ r₂ < m₁ * m₂ ∧
    crtPair m₁ m₂ r₁ r₂ ≡ r₁ [MOD m₁] ∧
    crtPair m₁ m₂ r₁ r₂ ≡ r₂ [MOD m₂] := by
  have hinv₁ := (modInv_spec hcop.symm hm₁).2
  have hinv₂ := (modInv_spec hcop hm₂).2
  have hmod : crtPair m₁ m₂ r₁ r₂ ≡
      r₁ * m₂ * modInv m₂ m₁ + r₂ * m₁ * modInv m₁ m₂ [MOD m₁ * m₂] :=
    Nat.mod_modEq _ (m₁ * m₂)
  refine ⟨Nat.mod_lt _ (Nat.mul_pos hm₁ hm₂), ?_, ?_⟩
  · have h1 : crtPair m₁ m₂ r₁ r₂ ≡
        r₁ * m₂ * modInv m₂ m₁ + r₂ * m₁ * modInv m₁ m₂ [MOD m₁] :=
      hmod.of_dvd (dvd_mul_right m₁ m₂)
    have h2 : r₁ * m₂ * modInv m₂ m₁ ≡ r₁ [MOD m₁] := by
      have := Nat.ModEq.mul_left r₁ hinv₁
      simpa [Nat.mul_assoc, Nat.mul_one] using this
    have h3 : r₂ * m₁ * modInv m₁ m₂ ≡ 0 [MOD m₁] := by
      rw [Nat.modEq_zero_iff_dvd]
      exact dvd_mul_of_dvd_left (dvd_mul_left m₁ r₂) _
    exact h1.trans (by simpa using h2.add h3)
  · have h1 : crtPair m₁ m₂ r₁ r₂ ≡
        r₁ * m₂ * modInv m₂ m₁ + r₂ * m₁ * modInv m₁ m₂ [MOD m₂] :=
      hmod.of_dvd (dvd_mul_left m₂ m₁)
    have h2 : r₁ * m₂ * modInv m₂ m₁ ≡ 0 [MOD m₂] := by
      rw [Nat.modEq_zero_iff_dvd]
      exact dvd_mul_of_dvd_left (dvd_mul_left m₂ r₁) _
    have h3 : r₂ * m₁ * modInv m₁ m₂ ≡ r₂ [MOD m₂] := by
      have := Nat.ModEq.mul_left r₂ hinv₂
      simpa [Nat.mul_assoc, Nat.mul_one] using this
    exact h1.trans (by simpa using h2.add h3)

/-! ## Section 3: Small-Multiplier CRT Basis, Smallness (`4 * H < K`), and Unique Signed Lift -/

/-- Target-modulus exponent `e₀` with `2 * ws'.sum < 3 ^ e₀`. -/
def amModMExp (ws' : List Nat) : Nat :=
  minExpAbove 3 (2 * ws'.sum)

/-- Target modulus `M = 3 ^ e₀ > 2 * ws'.sum`. -/
def amModM (ws' : List Nat) : Nat :=
  3 ^ amModMExp ws'

/-- Sign-modulus prime `p_j = oddPrimeSeq (j + 1)` (`5, 7, 11, ...`), strictly greater than `3`. -/
def amSignPrime (j : Nat) : Nat :=
  oddPrimeSeq (j + 1)

/-- Sign-modulus exponent `e_j` with `8 * ws'.length * M < p_j ^ e_j`. -/
def amSignExp (ws' : List Nat) (j : Nat) : Nat :=
  minExpAbove (amSignPrime j) (8 * ws'.length * amModM ws')

/-- Sign modulus `q_j = p_j ^ e_j > 8 * ws'.length * M`. -/
def amSignMod (ws' : List Nat) (j : Nat) : Nat :=
  amSignPrime j ^ amSignExp ws' j

/-- Product `K = ∏_{j < n'} q_j` of all sign moduli. -/
def amProdK (ws' : List Nat) : Nat :=
  ((List.range ws'.length).map (amSignMod ws')).prod

/-- Cofactor `K_j = K / q_j = ∏_{k ≠ j} q_k`. -/
def amCofactor (ws' : List Nat) (j : Nat) : Nat :=
  amProdK ws' / amSignMod ws' j

/-- Small multiplier `c_j ∈ [1, 2 * M)` satisfying `K_j * c_j ≡ ws'[j] [MOD M]` and `¬ p_j ∣ c_j`. -/
def amCoeff (ws' : List Nat) (j : Nat) : Nat :=
  let M := amModM ws'
  let r := (ws'.getD j 0 * modInv (amCofactor ws' j) M) % M
  if amSignPrime j ∣ r then r + M else r

/-- CRT basis element `θ_j = (K / q_j) * c_j`. -/
def amTheta (ws' : List Nat) (j : Nat) : Nat :=
  amCofactor ws' j * amCoeff ws' j

/-- Half-bound `H = ∑_{j < n'} θ_j` (so `4 * H < K` and `c = H + 1`). -/
def amHalfBound (ws' : List Nat) : Nat :=
  ((List.range ws'.length).map (amTheta ws')).sum

/-- Combined composite modulus `b = M * K`. -/
def amModulus (ws' : List Nat) : Nat :=
  amModM ws' * amProdK ws'

/-- Target quadratic residue `a = CRT(H² mod K, t'² mod M) < M * K`. -/
def amResidue (ws' : List Nat) (t' : Nat) : Nat :=
  crtPair (amProdK ws') (amModM ws') (amHalfBound ws' ^ 2) (t' ^ 2)

/-- Bridge between `List.range` product and `Fin`-indexed product for `amProdK`. -/
theorem amProdK_eq_fin_prod (ws' : List Nat) :
    amProdK ws' = ∏ j : Fin ws'.length, amSignMod ws' j.1 := by
  unfold amProdK
  have h : ∀ (m : Nat) (f : Nat → Nat),
      ((List.range m).map f).prod = ∏ j : Fin m, f j.1 := by
    intro m f
    induction m with
    | zero => simp
    | succ m ih =>
        rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
          List.prod_singleton, ih, Fin.prod_univ_castSucc]
        simp
  exact h ws'.length (amSignMod ws')

/-- Bridge between `List.range` sum and `Fin`-indexed sum for `amHalfBound`. -/
theorem amHalfBound_eq_fin_sum (ws' : List Nat) :
    amHalfBound ws' = ∑ j : Fin ws'.length, amTheta ws' j.1 := by
  unfold amHalfBound
  have h : ∀ (m : Nat) (f : Nat → Nat),
      ((List.range m).map f).sum = ∑ j : Fin m, f j.1 := by
    intro m f
    induction m with
    | zero => simp
    | succ m ih =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton, ih, Fin.sum_univ_castSucc]
        simp
  exact h ws'.length (amTheta ws')

/-- Specification of `amModM`: `1 ≤ e₀`, `2 * ws'.sum < M`, `0 < M`, and `M ≤ 3 * (2 * ws'.sum + 1)`. -/
theorem amModM_spec (ws' : List Nat) :
    1 ≤ amModMExp ws' ∧ 2 * ws'.sum < amModM ws' ∧ 0 < amModM ws' ∧
    amModM ws' ≤ 3 * (2 * ws'.sum + 1) := by
  have h := minExpAbove_spec (p := 3) (B := 2 * ws'.sum) (by decide)
  exact ⟨h.1, h.2.1, Nat.lt_of_le_of_lt (Nat.zero_le _) h.2.1, h.2.2⟩

/-- Every `amSignPrime j` is an odd prime strictly greater than `3`. -/
theorem amSignPrime_spec (j : Nat) :
    (amSignPrime j).Prime ∧ 3 < amSignPrime j ∧ amSignPrime j ≠ 2 ∧
    amSignPrime j ≤ 3 * 2 ^ (j + 1) := by
  have hspec := oddPrimeSeq_spec (j + 1)
  have hgt : oddPrimeSeq 0 < oddPrimeSeq (j + 1) := oddPrimeSeq_strictMono (Nat.succ_pos j)
  exact ⟨hspec.2.1, hgt, oddPrimeSeq_ne_two (j + 1), hspec.2.2⟩

/-- Specification of `amSignMod ws' j`: `1 ≤ e_j`, `8 * ws'.length * M < q_j`, `0 < q_j`, and
`q_j ≤ p_j * (8 * ws'.length * M + 1)`. -/
theorem amSignMod_spec (ws' : List Nat) (j : Nat) :
    1 ≤ amSignExp ws' j ∧
    8 * ws'.length * amModM ws' < amSignMod ws' j ∧
    0 < amSignMod ws' j ∧
    amSignMod ws' j ≤ amSignPrime j * (8 * ws'.length * amModM ws' + 1) := by
  have hp := amSignPrime_spec j
  have h := minExpAbove_spec (p := amSignPrime j) (B := 8 * ws'.length * amModM ws') (by omega)
  exact ⟨h.1, h.2.1, Nat.lt_of_le_of_lt (Nat.zero_le _) h.2.1, h.2.2⟩

/-- Distinct sign moduli are pairwise coprime. -/
theorem amSignMod_coprime (ws' : List Nat) {j k : Nat} (hne : j ≠ k) :
    Nat.Coprime (amSignMod ws' j) (amSignMod ws' k) := by
  have hpj := (amSignPrime_spec j).1
  have hpk := (amSignPrime_spec k).1
  have hneP : amSignPrime j ≠ amSignPrime k := fun heq =>
    hne (Nat.succ.inj (oddPrimeSeq_strictMono.injective heq))
  exact ((Nat.coprime_primes hpj hpk).mpr hneP).pow _ _

/-- Every sign modulus is coprime to `amModM ws'`. -/
theorem amSignMod_coprime_M (ws' : List Nat) (j : Nat) :
    Nat.Coprime (amSignMod ws' j) (amModM ws') := by
  have hpj := amSignPrime_spec j
  have hne : amSignPrime j ≠ 3 := by omega
  exact ((Nat.coprime_primes hpj.1 Nat.prime_three).mpr hne).pow _ _

/-- `amProdK ws'` is positive and coprime to `amModM ws'`. -/
theorem amProdK_pos_and_coprime_M (ws' : List Nat) :
    0 < amProdK ws' ∧ Nat.Coprime (amProdK ws') (amModM ws') := by
  rw [amProdK_eq_fin_prod]
  refine ⟨Finset.prod_pos fun j _ => (amSignMod_spec ws' j.1).2.2.1, ?_⟩
  exact Nat.Coprime.prod_left fun j _ => amSignMod_coprime_M ws' j.1

/-- Exact cofactor identity: `amCofactor ws' j = ∏ k ∈ univ.erase j, q_k` and
`amCofactor ws' j * q_j = K`. -/
theorem amCofactor_spec (ws' : List Nat) (j : Fin ws'.length) :
    amCofactor ws' j.1 = ∏ k ∈ Finset.univ.erase j, amSignMod ws' k.1 ∧
    amCofactor ws' j.1 * amSignMod ws' j.1 = amProdK ws' ∧
    0 < amCofactor ws' j.1 := by
  have hK : amProdK ws' =
      amSignMod ws' j.1 * ∏ k ∈ Finset.univ.erase j, amSignMod ws' k.1 := by
    rw [amProdK_eq_fin_prod, ← Finset.mul_prod_erase Finset.univ (fun k : Fin ws'.length =>
      amSignMod ws' k.1) (Finset.mem_univ j)]
  have hqpos : 0 < amSignMod ws' j.1 := (amSignMod_spec ws' j.1).2.2.1
  have hdiv : amCofactor ws' j.1 = ∏ k ∈ Finset.univ.erase j, amSignMod ws' k.1 := by
    unfold amCofactor
    rw [hK, Nat.mul_div_cancel_left _ hqpos]
  refine ⟨hdiv, ?_, ?_⟩
  · rw [hdiv, mul_comm, ← hK]
  · rw [hdiv]
    exact Finset.prod_pos fun k _ => (amSignMod_spec ws' k.1).2.2.1

/-- `amCofactor ws' j` is coprime to both `amModM ws'` and `amSignMod ws' j` (and `amSignPrime j`). -/
theorem amCofactor_coprime (ws' : List Nat) (j : Fin ws'.length) :
    Nat.Coprime (amCofactor ws' j.1) (amModM ws') ∧
    Nat.Coprime (amCofactor ws' j.1) (amSignMod ws' j.1) ∧
    ¬ amSignPrime j.1 ∣ amCofactor ws' j.1 := by
  have hcf := (amCofactor_spec ws' j).1
  rw [hcf]
  have hM : Nat.Coprime (∏ k ∈ Finset.univ.erase j, amSignMod ws' k.1) (amModM ws') :=
    Nat.Coprime.prod_left fun k _ => amSignMod_coprime_M ws' k.1
  have hq : Nat.Coprime (∏ k ∈ Finset.univ.erase j, amSignMod ws' k.1) (amSignMod ws' j.1) :=
    Nat.Coprime.prod_left fun k hk =>
      amSignMod_coprime ws' (fun heq => (Finset.mem_erase.mp hk).1 (Fin.ext heq))
  have hnd : ¬ amSignPrime j.1 ∣ ∏ k ∈ Finset.univ.erase j, amSignMod ws' k.1 := by
    have hpj := (amSignPrime_spec j.1).1
    have hej := (amSignMod_spec ws' j.1).1
    have hdvd : amSignPrime j.1 ∣ amSignMod ws' j.1 := dvd_pow_self _ (by omega)
    intro hdiv
    have hcop1 := Nat.Coprime.coprime_dvd_right hdvd hq
    have h1 := Nat.dvd_gcd hdiv (dvd_refl (amSignPrime j.1))
    rw [hcop1.gcd_eq_one] at h1
    exact hpj.not_dvd_one h1
  exact ⟨hM, hq, hnd⟩

/-- Every distinct sign modulus `q_j` divides `amCofactor ws' k` for `k ≠ j`. -/
theorem amSignMod_dvd_amCofactor (ws' : List Nat) {j k : Fin ws'.length} (hne : j ≠ k) :
    amSignMod ws' j.1 ∣ amCofactor ws' k.1 := by
  rw [(amCofactor_spec ws' k).1]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)

/-- Properties of the small multiplier `amCoeff ws' j`:
`1 ≤ c_j < 2 * M`, `¬ p_j ∣ c_j`, and `K_j * c_j ≡ ws'[j] [MOD M]`. -/
theorem amCoeff_spec (ws' : List Nat) (j : Fin ws'.length) :
    1 ≤ amCoeff ws' j.1 ∧
    amCoeff ws' j.1 < 2 * amModM ws' ∧
    ¬ amSignPrime j.1 ∣ amCoeff ws' j.1 ∧
    amTheta ws' j.1 ≡ ws'[j.1] [MOD amModM ws'] := by
  set M := amModM ws'
  have hMpos : 0 < M := (amModM_spec ws').2.2.1
  have hpj := amSignPrime_spec j.1
  have hMcop : Nat.Coprime (amSignPrime j.1) M := by
    have hne : amSignPrime j.1 ≠ 3 := by omega
    exact ((Nat.coprime_primes hpj.1 Nat.prime_three).mpr hne).pow_right _
  have hpj_ndvd_M : ¬ amSignPrime j.1 ∣ M := by
    intro hd
    have := Nat.dvd_gcd (dvd_refl (amSignPrime j.1)) hd
    rw [hMcop.gcd_eq_one] at this
    exact hpj.1.not_dvd_one this
  set r := (ws'.getD j.1 0 * modInv (amCofactor ws' j.1) M) % M
  have hrlt : r < M := Nat.mod_lt _ hMpos
  have hget : ws'.getD j.1 0 = ws'[j.1] := by
    rw [List.getD, List.getElem?_eq_getElem j.2]; rfl
  have htheta_mod : amCofactor ws' j.1 * r ≡ ws'[j.1] [MOD M] := by
    have hinv := (modInv_spec (amCofactor_coprime ws' j).1 hMpos).2
    have h1 : r ≡ ws'[j.1] * modInv (amCofactor ws' j.1) M [MOD M] := by
      simpa [r, hget] using Nat.mod_modEq (ws'[j.1] * modInv (amCofactor ws' j.1) M) M
    have h2 : amCofactor ws' j.1 * r ≡
        amCofactor ws' j.1 * (ws'[j.1] * modInv (amCofactor ws' j.1) M) [MOD M] :=
      Nat.ModEq.mul_left _ h1
    have h3 : amCofactor ws' j.1 * (ws'[j.1] * modInv (amCofactor ws' j.1) M) =
        ws'[j.1] * (amCofactor ws' j.1 * modInv (amCofactor ws' j.1) M) := by ring
    have h4 : ws'[j.1] * (amCofactor ws' j.1 * modInv (amCofactor ws' j.1) M) ≡
        ws'[j.1] * 1 [MOD M] := Nat.ModEq.mul_left _ hinv
    rw [Nat.mul_one] at h4
    exact h2.trans (h3 ▸ h4)
  unfold amTheta amCoeff
  change 1 ≤ (if amSignPrime j.1 ∣ r then r + M else r) ∧
    (if amSignPrime j.1 ∣ r then r + M else r) < 2 * M ∧
    ¬ amSignPrime j.1 ∣ (if amSignPrime j.1 ∣ r then r + M else r) ∧
    amCofactor ws' j.1 * (if amSignPrime j.1 ∣ r then r + M else r) ≡ ws'[j.1] [MOD M]
  split_ifs with hdiv
  · refine ⟨by omega, by omega, ?_, ?_⟩
    · intro hsum
      exact hpj_ndvd_M ((Nat.dvd_add_right hdiv).mp hsum)
    · have hadd : r + M ≡ r [MOD M] := Nat.add_mod_right r M
      exact (Nat.ModEq.mul_left _ hadd).trans htheta_mod
  · have hrpos : 1 ≤ r := by
      by_contra h0
      have hr0 : r = 0 := by omega
      exact hdiv (hr0 ▸ dvd_zero _)
    exact ⟨hrpos, by omega, hdiv, htheta_mod⟩

/-- `amSignPrime j` does not divide `amTheta ws' j`, while `q_j` divides `amTheta ws' k` for all
`k ≠ j`. Hence `amHalfBound ws' ≡ amTheta ws' j [MOD q_j]` and `Nat.Coprime H q_j`. -/
theorem amTheta_and_H_mod_signMod (ws' : List Nat) (j : Fin ws'.length) :
    ¬ amSignPrime j.1 ∣ amTheta ws' j.1 ∧
    (∀ k : Fin ws'.length, k ≠ j → amSignMod ws' j.1 ∣ amTheta ws' k.1) ∧
    amHalfBound ws' ≡ amTheta ws' j.1 [MOD amSignMod ws' j.1] ∧
    Nat.Coprime (amTheta ws' j.1) (amSignMod ws' j.1) ∧
    Nat.Coprime (amHalfBound ws') (amSignMod ws' j.1) := by
  have hpj := (amSignPrime_spec j.1).1
  have hnd_cf := (amCofactor_coprime ws' j).2.2
  have hnd_c := (amCoeff_spec ws' j).2.2.1
  have hnd_th : ¬ amSignPrime j.1 ∣ amTheta ws' j.1 := by
    unfold amTheta
    intro hd
    rcases hpj.dvd_mul.mp hd with h1 | h2
    · exact hnd_cf h1
    · exact hnd_c h2
  have hcop_th : Nat.Coprime (amTheta ws' j.1) (amSignMod ws' j.1) :=
    ((hpj.coprime_iff_not_dvd.mpr hnd_th).symm).pow_right _
  have hdvd_other : ∀ k : Fin ws'.length, k ≠ j → amSignMod ws' j.1 ∣ amTheta ws' k.1 := by
    intro k hne
    unfold amTheta
    exact dvd_mul_of_dvd_left (amSignMod_dvd_amCofactor ws' hne.symm) _
  have hHmod : amHalfBound ws' ≡ amTheta ws' j.1 [MOD amSignMod ws' j.1] := by
    rw [amHalfBound_eq_fin_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have hrest : amSignMod ws' j.1 ∣ ∑ k ∈ Finset.univ.erase j, amTheta ws' k.1 :=
      Finset.dvd_sum fun k hk => hdvd_other k (Finset.mem_erase.mp hk).1
    have h0 : (∑ k ∈ Finset.univ.erase j, amTheta ws' k.1) ≡ 0 [MOD amSignMod ws' j.1] :=
      Nat.modEq_zero_iff_dvd.mpr hrest
    simpa [Nat.add_zero] using (Nat.ModEq.refl (amTheta ws' j.1)).add h0
  have hcop_H : Nat.Coprime (amHalfBound ws') (amSignMod ws' j.1) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hgcd : Nat.gcd (amHalfBound ws') (amSignMod ws' j.1) =
        Nat.gcd (amTheta ws' j.1) (amSignMod ws' j.1) := hHmod.gcd_eq
    rw [hgcd]
    exact hcop_th.gcd_eq_one
  exact ⟨hnd_th, hdvd_other, hHmod, hcop_th, hcop_H⟩

/-- **Smallness of Each Basis Element (`amTheta_small`):**
`4 * ws'.length * amTheta ws' j < amProdK ws'` for every `j : Fin ws'.length`. -/
theorem amTheta_small (ws' : List Nat) (j : Fin ws'.length) :
    4 * ws'.length * amTheta ws' j.1 < amProdK ws' := by
  have hcf := amCofactor_spec ws' j
  have hc := (amCoeff_spec ws' j).2.1
  have hq := (amSignMod_spec ws' j.1).2.1
  have hnpos : 0 < ws'.length := Nat.lt_of_le_of_lt (Nat.zero_le _) j.2
  have h1 : amTheta ws' j.1 < amCofactor ws' j.1 * (2 * amModM ws') :=
    Nat.mul_lt_mul_of_pos_left hc hcf.2.2
  calc 4 * ws'.length * amTheta ws' j.1
      < 4 * ws'.length * (amCofactor ws' j.1 * (2 * amModM ws')) :=
        Nat.mul_lt_mul_of_pos_left h1 (by omega)
    _ = amCofactor ws' j.1 * (8 * ws'.length * amModM ws') := by ring
    _ < amCofactor ws' j.1 * amSignMod ws' j.1 :=
        Nat.mul_lt_mul_of_pos_left hq hcf.2.2
    _ = amProdK ws' := hcf.2.1

/-- **Half-Bound Smallness (`amHalfBound_small`):**
Whenever `1 ≤ ws'.length`, `4 * amHalfBound ws' < amProdK ws'`. -/
theorem amHalfBound_small {ws' : List Nat} (hn : 1 ≤ ws'.length) :
    4 * amHalfBound ws' < amProdK ws' := by
  rw [amHalfBound_eq_fin_sum]
  have hsum : ∑ j : Fin ws'.length, 4 * ws'.length * amTheta ws' j.1 <
      ∑ _j : Fin ws'.length, amProdK ws' := by
    have hne : (Finset.univ : Finset (Fin ws'.length)).Nonempty :=
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    exact Finset.sum_lt_sum_of_nonempty hne fun j _ => amTheta_small ws' j
  have hlhs : ∑ j : Fin ws'.length, 4 * ws'.length * amTheta ws' j.1 =
      ws'.length * (4 * ∑ j : Fin ws'.length, amTheta ws' j.1) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hrhs : (∑ _j : Fin ws'.length, amProdK ws') = ws'.length * amProdK ws' := by
    simp
  rw [hlhs, hrhs] at hsum
  exact Nat.lt_of_mul_lt_mul_left hsum

/-- **Prime-Power Root Characterization (`sq_eq_Hsq_mod_primePow_iff`):**
Since `q_j = p_j ^ e_j` is an odd prime power and `H ≡ θ_j [MOD q_j]` is a unit modulo `q_j`,
`x ^ 2 ≡ H ^ 2 [MOD q_j]` holds iff `(x : ZMod q_j) = ±(θ_j : ZMod q_j)`. -/
theorem sq_eq_Hsq_mod_primePow_iff (ws' : List Nat) (j : Fin ws'.length) (x : Nat) :
    x ^ 2 ≡ amHalfBound ws' ^ 2 [MOD amSignMod ws' j.1] ↔
      (x : ZMod (amSignMod ws' j.1)) = (amTheta ws' j.1 : ZMod (amSignMod ws' j.1)) ∨
      (x : ZMod (amSignMod ws' j.1)) = -(amTheta ws' j.1 : ZMod (amSignMod ws' j.1)) := by
  set q := amSignMod ws' j.1
  have hpj := amSignPrime_spec j.1
  have hej := (amSignMod_spec ws' j.1).1
  have hmodH := (amTheta_and_H_mod_signMod ws' j).2.2.1
  have hcop_th := (amTheta_and_H_mod_signMod ws' j).2.2.2.1
  have hHcast : (amHalfBound ws' : ZMod q) = (amTheta ws' j.1 : ZMod q) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmodH
  constructor
  · intro hsq
    have hsqZ : (x : ZMod q) ^ 2 = (amTheta ws' j.1 : ZMod q) ^ 2 := by
      have h1 : ((x ^ 2 : Nat) : ZMod q) = ((amHalfBound ws' ^ 2 : Nat) : ZMod q) :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mpr hsq
      push_cast at h1
      rwa [hHcast] at h1
    let u : (ZMod q)ˣ := ZMod.unitOfCoprime (amTheta ws' j.1) hcop_th
    have hu : (u : ZMod q) = (amTheta ws' j.1 : ZMod q) := ZMod.coe_unitOfCoprime _ _
    have hres := zmod_primePow_sq_eq_unit_sq hpj.1 hpj.2.2.1 hej u (x : ZMod q) (by rwa [hu])
    rwa [hu] at hres
  · intro hpm
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    rw [hHcast]
    rcases hpm with hpos | hneg
    · rw [hpos]
    · rw [hneg, neg_sq]

/-- Target-modulus root characterization: when `Nat.Coprime t' 3`, `x ^ 2 ≡ t' ^ 2 [MOD M]` holds
iff `(x : ZMod M) = ±(t' : ZMod M)`. -/
theorem sq_eq_target_mod_M_iff (ws' : List Nat) {t' : Nat} (hcop3 : Nat.Coprime t' 3) (x : Nat) :
    x ^ 2 ≡ t' ^ 2 [MOD amModM ws'] ↔
      (x : ZMod (amModM ws')) = (t' : ZMod (amModM ws')) ∨
      (x : ZMod (amModM ws')) = -(t' : ZMod (amModM ws')) := by
  set M := amModM ws'
  have he0 := (amModM_spec ws').1
  have hcopM : Nat.Coprime t' M := hcop3.pow_right (amModMExp ws')
  constructor
  · intro hsq
    have hsqZ : (x : ZMod M) ^ 2 = (t' : ZMod M) ^ 2 := by
      have h1 : ((x ^ 2 : Nat) : ZMod M) = ((t' ^ 2 : Nat) : ZMod M) :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mpr hsq
      simpa using h1
    let u : (ZMod M)ˣ := ZMod.unitOfCoprime t' hcopM
    have hu : (u : ZMod M) = (t' : ZMod M) := ZMod.coe_unitOfCoprime _ _
    have hres := zmod_primePow_sq_eq_unit_sq Nat.prime_three (by decide) he0 u (x : ZMod M)
      (by rwa [hu])
    rwa [hu] at hres
  · intro hpm
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    rcases hpm with hpos | hneg
    · rw [hpos]
    · rw [hneg, neg_sq]

/-- Any natural `x` satisfying `x ^ 2 ≡ H ^ 2 [MOD q_j]` is strictly positive (roots are never `0`). -/
theorem root_pos_of_sq_mod_signMod (ws' : List Nat) (j : Fin ws'.length) {x : Nat}
    (hsq : x ^ 2 ≡ amHalfBound ws' ^ 2 [MOD amSignMod ws' j.1]) :
    0 < x := by
  by_contra h0
  have hx0 : x = 0 := by omega
  subst hx0
  have hdvd : amSignMod ws' j.1 ∣ amHalfBound ws' ^ 2 :=
    Nat.modEq_zero_iff_dvd.mp (by simpa using hsq.symm)
  have hcop : Nat.Coprime (amHalfBound ws' ^ 2) (amSignMod ws' j.1) :=
    (amTheta_and_H_mod_signMod ws' j).2.2.2.2.pow_left 2
  have h1 : amSignMod ws' j.1 ∣ 1 := by
    have := Nat.dvd_gcd hdvd (dvd_refl (amSignMod ws' j.1))
    rwa [hcop.gcd_eq_one] at this
  have hgt := (amSignMod_spec ws' j.1).2.1
  have hle := Nat.le_of_dvd Nat.one_pos h1
  have hMpos : 1 ≤ amModM ws' := (amModM_spec ws').2.2.1
  have hnpos : 1 ≤ ws'.length := Nat.lt_of_le_of_lt (Nat.zero_le _) j.2
  nlinarith

/-- Product-of-coprime-moduli divisibility in `ℤ`: if `q_j ∣ d` for every `j : Fin ws'.length`,
then `K = ∏ q_j` divides `d`. -/
theorem amProdK_dvd_int_of_forall_signMod_dvd (ws' : List Nat) {d : Int}
    (hd : ∀ j : Fin ws'.length, (amSignMod ws' j.1 : Int) ∣ d) :
    (amProdK ws' : Int) ∣ d := by
  have hcast : (amProdK ws' : Int) = ∏ j : Fin ws'.length, (amSignMod ws' j.1 : Int) := by
    rw [amProdK_eq_fin_prod]; push_cast; rfl
  rw [hcast]
  refine Finset.prod_dvd_of_coprime ?_ fun j _ => hd j
  intro j _ k _ hne
  exact (Nat.isCoprime_iff_coprime.mpr (amSignMod_coprime ws' (fun heq => hne (Fin.ext heq))))

/-- **Unique Signed Lift (`signed_lift_unique`):**
If `K ∣ (x - s)` in `ℤ`, `0 ≤ x ≤ H`, `|s| ≤ H`, and `4 * H < K`, then `x = s`! -/
theorem signed_lift_unique {K H : Nat} {x s : Int}
    (hdvd : (K : Int) ∣ x - s)
    (hx0 : 0 ≤ x) (hxH : x ≤ (H : Int))
    (hsLo : -(H : Int) ≤ s) (hsHi : s ≤ (H : Int))
    (hsmall : 4 * H < K) :
    x = s := by
  rcases hdvd with ⟨m, hm⟩
  have hdiff_le : x - s ≤ 2 * (H : Int) := by linarith
  have hdiff_ge : -(2 * (H : Int)) ≤ x - s := by linarith
  have hm0 : m = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : m ≤ -1 := by omega
      have hKpos : (0 : Int) < (K : Int) := by omega
      have : (K : Int) * m ≤ -(K : Int) := by nlinarith
      linarith
    · have : 1 ≤ m := by omega
      have hKpos : (0 : Int) < (K : Int) := by omega
      have : (K : Int) ≤ (K : Int) * m := by nlinarith
      linarith
  rw [hm0, mul_zero] at hm
  linarith

/-- **Root-Gap Lower Bound (`root_ge_K_sub_H_of_gt_H`):**
If `K ∣ (x - s)` for `x : Nat`, `|s| ≤ H`, `4 * H < K`, and `H < x`, then `K - H ≤ x`!
This large empty interval `(H, K - H)` is what enables the exact `AN1 → AN8` Diophantine lift. -/
theorem root_ge_K_sub_H_of_gt_H {K H x : Nat} {s : Int}
    (hdvd : (K : Int) ∣ (x : Int) - s)
    (hsLo : -(H : Int) ≤ s) (hsHi : s ≤ (H : Int))
    (hsmall : 4 * H < K) (hgt : H < x) :
    K - H ≤ x := by
  rcases hdvd with ⟨m, hm⟩
  have hpos : (0 : Int) < (x : Int) - s := by omega
  have hm_pos : 1 ≤ m := by
    by_contra hle
    have hm0 : m ≤ 0 := by omega
    have hKnn : (0 : Int) ≤ (K : Int) := by omega
    have : (K : Int) * m ≤ 0 := by nlinarith
    linarith
  have hKm : (K : Int) ≤ (K : Int) * m := by nlinarith
  omega

/-- Signed sum of basis elements `∑ j, signInt (σ j) * θ_j` in `ℤ`. -/
def amSignedThetaSum (ws' : List Nat) (σ : Fin ws'.length → Bool) : Int :=
  ∑ j : Fin ws'.length, signInt (σ j) * (amTheta ws' j.1 : Int)

/-- Every signed basis sum lies in `[-H, H]`. -/
theorem amSignedThetaSum_bounds (ws' : List Nat) (σ : Fin ws'.length → Bool) :
    -(amHalfBound ws' : Int) ≤ amSignedThetaSum ws' σ ∧
    amSignedThetaSum ws' σ ≤ (amHalfBound ws' : Int) := by
  have hH : (amHalfBound ws' : Int) = ∑ j : Fin ws'.length, (amTheta ws' j.1 : Int) := by
    rw [amHalfBound_eq_fin_sum]; push_cast; rfl
  rw [hH]
  unfold amSignedThetaSum
  constructor
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    cases σ j
    · simp [signInt]
    · simp only [signInt, ↓reduceIte, one_mul]; omega
  · refine Finset.sum_le_sum fun j _ => ?_
    cases σ j
    · simp only [signInt, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul]; omega
    · simp [signInt]

/-- Congruence of `amSignedThetaSum ws' σ` modulo every `q_j` and modulo `M`. -/
theorem amSignedThetaSum_congr (ws' : List Nat) (σ : Fin ws'.length → Bool) :
    (∀ j : Fin ws'.length,
      (amSignedThetaSum ws' σ : ZMod (amSignMod ws' j.1)) =
        (signInt (σ j) : ZMod (amSignMod ws' j.1)) *
          (amTheta ws' j.1 : ZMod (amSignMod ws' j.1))) ∧
    ((amSignedThetaSum ws' σ : ZMod (amModM ws')) =
      (signedSum ws' σ : ZMod (amModM ws'))) := by
  constructor
  · intro j
    unfold amSignedThetaSum
    push_cast
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have hzero :
        (∑ k ∈ Finset.univ.erase j,
          (signInt (σ k) : ZMod (amSignMod ws' j.1)) *
            (amTheta ws' k.1 : ZMod (amSignMod ws' j.1))) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hdvd := (amTheta_and_H_mod_signMod ws' j).2.1 k (Finset.mem_erase.mp hk).1
      have h0 : (amTheta ws' k.1 : ZMod (amSignMod ws' j.1)) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
      rw [h0, mul_zero]
    rw [hzero, add_zero]
  · unfold amSignedThetaSum signedSum
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    have hmod : (amTheta ws' j.1 : ZMod (amModM ws')) = (ws'[j.1] : ZMod (amModM ws')) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr (amCoeff_spec ws' j).2.2.2
    rw [hmod]

/-- Every `x : Nat` with `x ^ 2 ≡ H ^ 2 [MOD K]` determines an explicit sign vector `σ` such that
`K ∣ ((x : Int) - amSignedThetaSum ws' σ)`. -/
theorem exists_sign_mod_K_of_sq_mod_K (ws' : List Nat) {x : Nat}
    (hsq : x ^ 2 ≡ amHalfBound ws' ^ 2 [MOD amProdK ws']) :
    ∃ σ : Fin ws'.length → Bool,
      (amProdK ws' : Int) ∣ (x : Int) - amSignedThetaSum ws' σ := by
  let σ : Fin ws'.length → Bool := fun j =>
    decide ((x : ZMod (amSignMod ws' j.1)) = (amTheta ws' j.1 : ZMod (amSignMod ws' j.1)))
  refine ⟨σ, amProdK_dvd_int_of_forall_signMod_dvd ws' fun j => ?_⟩
  have hqj_dvd_K : amSignMod ws' j.1 ∣ amProdK ws' := by
    rw [← (amCofactor_spec ws' j).2.1]
    exact dvd_mul_left _ _
  have hsq_j : x ^ 2 ≡ amHalfBound ws' ^ 2 [MOD amSignMod ws' j.1] := hsq.of_dvd hqj_dvd_K
  have hpm := (sq_eq_Hsq_mod_primePow_iff ws' j x).mp hsq_j
  have hcongr := (amSignedThetaSum_congr ws' σ).1 j
  have heqZ : (((x : Int) - amSignedThetaSum ws' σ : Int) : ZMod (amSignMod ws' j.1)) = 0 := by
    push_cast
    rw [hcongr]
    by_cases hpos : (x : ZMod (amSignMod ws' j.1)) = (amTheta ws' j.1 : ZMod (amSignMod ws' j.1))
    · have hσj : σ j = true := by simp [σ, hpos]
      rw [hσj, signInt]; simp [hpos]
    · have hneg : (x : ZMod (amSignMod ws' j.1)) =
          -(amTheta ws' j.1 : ZMod (amSignMod ws' j.1)) := hpm.resolve_left hpos
      have hσj : σ j = false := by simp [σ, hpos]
      rw [hσj, signInt]; simp [hneg]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp heqZ

end PNP.SignedSubsetSumCRTCore
