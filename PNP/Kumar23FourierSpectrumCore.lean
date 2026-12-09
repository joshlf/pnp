/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.Rat.Floor
import PNP.Kumar23FourierTailBase
import PNP.Kumar23MultiSwitchingAndDepthCollapseCore

/-!
# Kumar (2023) Fourier spectrum of `GC⁰(k)`: ESFT, SLTP, InfK, L1, and symmetric correlation

This module instantiates the abstract toolkit of `Kumar23FourierTailBase` for the layered
`GC⁰(k)` circuits `LayeredGC0` of `Kumar23GC0AndLTFBalanceCore`, formalizing Section 4.4 of
Vinayak M. Kumar, *"Tight Correlation Bounds for Circuits Between AC⁰ and TC⁰"* (CCC 2023,
https://doi.org/10.4230/LIPIcs.CCC.2023.18) with Gold-OA inlines of Avishay Tal (CCC 2017,
https://doi.org/10.4230/LIPIcs.CCC.2017.15). All statements are in pure `ℚ` with explicit constants.

1. **Chebyshev tail and Lemma 10' (Section 1, `[P2-KUM23-CHEBYSHEV-GAP]`).** The exact variance
   `variance_liveOn` of the live count, the Chebyshev bound
   `Pr[liveOn U ρ < j] ≤ 16(1 - p)/(|U| p)` for `j ≤ 3|U|p/4 + 1` (`chebyshev_liveOn_lt`), and
   `W^{≥ ℓ}[f] ≤ 2 𝔼_ρ[W^{≥ j}[f|ρ]]` whenever `ℓ p ≥ 32` (`tal_lem10_chebyshev`, including the
   `j = ⌈3ℓp/4⌉` form `tal_lem10_chebyshev_ceil`).
2. **Theorem 46 (Section 2, `[P2-KUM23-E8]`).** With `P = gc0InvP k m d` (so Corollary 32's star
   probability is `1/P`, i.e. `p = 1/(256 w)` at bottom width `w = 1`) and
   `T = gc0Period k m d = 2P(2^d - 1)`: `kumar23_gc0_esft` proves
   `W^{≥ ℓ}[C] ≤ 32(4d + 1) 2^k (1/2)^{⌊ℓ/T⌋}` by the LMN route (Lemma 10', DT vanishing,
   `kumar23_cor32_layered_collapse`) rather than Kumar's hybrid induction through Lemma 13. The
   constants differ from Kumar's printed `4^d 2^{-ℓ/(80w(128(k + log m))^{d-1}) + k}`.
3. **Theorem 47(1–4) (Section 3).** ESFT without the `2^k` prefactor (`kumar23_thm47_esft`, via
   `esft_absorb_two_pow`), InfK (`kumar23_thm47_infK`), L1 (`kumar23_thm47_L1`), and SLTP in
   exact-degree and tail form (`kumar23_thm47_sltp_eq`, `kumar23_thm47_sltp`), all with
   `t`-parameter `4kT - 1`.
4. **Theorem 50 (Section 4, `[P2-KUM23-E9]`).** `kumar23_thm50_gc0` bounds the correlation of `C`
   with any symmetric `g` by `|ĝ(∅)| + (128(4d + 1) + 1) δ` under the cube-form strengthened
   hypothesis `1024 k^3 T^3 λ ≤ n` (the squared form of `k (k + log m)^{d-1} ≤ c (n/(k + log n))^{1/3}`
   with `T = Θ_d((k + log m)^{d-1})` and `λ = Θ(k + log n)`), `δ^2 n ≥ 64 k^2 T^2`, and
   `δ^2 ≥ 32(4d + 1) 2^{-λ}`. Square roots appear only in squared form, and the `4^d` versus
   `2^d` slip of the printed proof does not arise because all constants are explicit.

Scope: Kumar's Theorem 62 and Theorem 47(5) (Fourier concentration, FMC) are not formalized.
The instantiation covers `LayeredGC0` circuits (bottom width `1`, depth `≥ 2`); Kumar's
`GC⁰_d(k) ∘ {AND, OR}_w` with general bottom width `w` and the depth-2 base case Lemma 44 are not
separately stated.
-/

set_option autoImplicit false

namespace PNP.Kumar23FourierSpectrumCore

open scoped BigOperators
open PNP.Hastad14CommonDecisionTreeCore
open PNP.Hastad14CircuitCollapseCore
open PNP.Kumar23GC0AndLTFBalanceCore
open PNP.Kumar23MultiSwitchingAndDepthCollapseCore
open PNP.Kumar23FourierTailBase

/-! ## Section 1: Pure-`ℚ` Chebyshev tail for live counts and Lemma 10' -/

/-- Single-coordinate marginal of `R_p`: `𝔼_ρ[h(ρ_i)] = ∑_o coordWeight p o · h o`. -/
theorem sum_restrWeight_coord {n : Nat} (p : ℚ) (i : Fin n) (h : Option Bool → ℚ) :
    ∑ ρ : Restr n, restrWeight p ρ * h (ρ i) = ∑ o : Option Bool, coordWeight p o * h o := by
  have hfac := sum_prodWeight_mul_prod (fun _ => p) (fun k o => if k = i then h o else 1)
  have hl : ∀ ρ : Restr n, ∏ k, (if k = i then h (ρ k) else 1) = h (ρ i) := by
    intro ρ; rw [Fintype.prod_ite_eq']
  simp_rw [hl] at hfac
  simp_rw [restrWeight_eq_prodWeight]
  rw [hfac, Fintype.prod_eq_single i]
  · simp
  · intro k hk; simp only [hk, ↓reduceIte, mul_one]; exact sum_coordWeight p

/-- Pair marginal of `R_p` at distinct coordinates: independence of `ρ_i` and `ρ_j`. -/
theorem sum_restrWeight_coord_pair {n : Nat} (p : ℚ) {i j : Fin n} (hij : i ≠ j)
    (h h' : Option Bool → ℚ) :
    ∑ ρ : Restr n, restrWeight p ρ * (h (ρ i) * h' (ρ j)) =
      (∑ o : Option Bool, coordWeight p o * h o) *
        (∑ o : Option Bool, coordWeight p o * h' o) := by
  have hfac := sum_prodWeight_mul_prod (fun _ => p)
    (fun k o => (if k = i then h o else 1) * (if k = j then h' o else 1))
  have hl : ∀ ρ : Restr n, ∏ k, ((if k = i then h (ρ k) else 1) *
      (if k = j then h' (ρ k) else 1)) = h (ρ i) * h' (ρ j) := by
    intro ρ; rw [Finset.prod_mul_distrib, Fintype.prod_ite_eq', Fintype.prod_ite_eq']
  simp_rw [hl] at hfac
  simp_rw [restrWeight_eq_prodWeight]
  rw [hfac, Fintype.prod_eq_mul i j hij]
  · simp [hij, Ne.symm hij]
  · intro k ⟨hki, hkj⟩; simp only [hki, hkj, ↓reduceIte, mul_one]; exact sum_coordWeight p

/-- `liveOn U ρ` as a sum of indicators. -/
theorem liveOn_cast_eq_sum {n : Nat} (U : Finset (Fin n)) (ρ : Restr n) :
    (liveOn U ρ : ℚ) = ∑ i ∈ U, (if ρ i = none then (1 : ℚ) else 0) := by
  unfold liveOn
  rw [Finset.card_filter]
  push_cast
  rfl

/-- **Exact variance of the live count:** `𝔼_{ρ ~ R_p}[(liveOn U ρ - |U| p)^2] = |U| p (1 - p)`. -/
theorem variance_liveOn {n : Nat} (p : ℚ) (U : Finset (Fin n)) :
    ∑ ρ : Restr n, restrWeight p ρ * ((liveOn U ρ : ℚ) - U.card * p) ^ 2 =
      U.card * p * (1 - p) := by
  let y : Option Bool → ℚ := fun o => (if o = none then 1 else 0) - p
  have hX : ∀ ρ : Restr n, (liveOn U ρ : ℚ) - U.card * p = ∑ i ∈ U, y (ρ i) := by
    intro ρ
    rw [liveOn_cast_eq_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hy1 : ∑ o : Option Bool, coordWeight p o * y o = 0 := by
    simp [y, Fintype.sum_option, coordWeight]; ring
  have hy2 : ∑ o : Option Bool, coordWeight p o * (y o * y o) = p * (1 - p) := by
    simp [y, Fintype.sum_option, coordWeight]; ring
  have hpair : ∀ i j : Fin n, ∑ ρ : Restr n, restrWeight p ρ * (y (ρ i) * y (ρ j)) =
      if i = j then p * (1 - p) else 0 := by
    intro i j
    split_ifs with hij
    · subst hij; rw [sum_restrWeight_coord p i (fun o => y o * y o)]; exact hy2
    · rw [sum_restrWeight_coord_pair p hij y y, hy1, zero_mul]
  simp_rw [hX, sq, Finset.sum_mul_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_comm)]
  simp_rw [hpair]
  rw [Finset.sum_congr rfl (fun i hi =>
    (show (∑ j ∈ U, if i = j then p * (1 - p) else 0) = p * (1 - p) by simp [hi]))]
  rw [Finset.sum_const, nsmul_eq_mul]
  ring

/-- `Pr[j ≤ liveOn U ρ] + Pr[liveOn U ρ < j] = 1` under `R_p`. -/
theorem restrProb_ge_add_lt {n : Nat} (p : ℚ) (U : Finset (Fin n)) (j : Nat) :
    restrProb p (fun ρ => j ≤ liveOn U ρ) + restrProb p (fun ρ => liveOn U ρ < j) = 1 := by
  unfold restrProb
  rw [← Finset.sum_add_distrib, ← sum_restrWeight (n := n) p]
  apply Finset.sum_congr rfl; intro ρ _
  by_cases h : j ≤ liveOn U ρ
  · simp [h, not_lt.mpr h]
  · simp [h, lt_of_not_ge h]

/-- **Pure-`ℚ` Chebyshev tail (`[P2-KUM23-CHEBYSHEV-GAP]`):** for `0 < p ≤ 1`, `|U| ≥ 1`, and
`j ≤ 3|U|p/4 + 1`, `Pr_{ρ ~ R_p}[liveOn U ρ < j] ≤ 16(1 - p)/(|U| p)`. -/
theorem chebyshev_liveOn_lt {n : Nat} {p : ℚ} (hp0 : 0 < p) (hp1 : p ≤ 1) (U : Finset (Fin n))
    (hU : 0 < U.card) (j : Nat) (hj : (j : ℚ) ≤ 3 * (U.card : ℚ) * p / 4 + 1) :
    restrProb p (fun ρ => liveOn U ρ < j) ≤ 16 * (1 - p) / ((U.card : ℚ) * p) := by
  have hUq : (0 : ℚ) < U.card := by exact_mod_cast hU
  have hμ : (0 : ℚ) < (U.card : ℚ) * p := mul_pos hUq hp0
  have hpt : ∀ ρ : Restr n, (if liveOn U ρ < j then restrWeight p ρ else 0) ≤
      restrWeight p ρ * (16 / ((U.card : ℚ) * p) ^ 2 * ((liveOn U ρ : ℚ) - U.card * p) ^ 2) := by
    intro ρ
    have hw := restrWeight_nonneg hp0.le hp1 ρ
    split_ifs with h
    · have hX : (liveOn U ρ : ℚ) + 1 ≤ j := by exact_mod_cast h
      have hdev : (U.card : ℚ) * p / 4 ≤ U.card * p - liveOn U ρ := by linarith
      have hsq : ((U.card : ℚ) * p) ^ 2 / 16 ≤ ((liveOn U ρ : ℚ) - U.card * p) ^ 2 := by
        have h0 : 0 ≤ (U.card : ℚ) * p / 4 := by positivity
        nlinarith
      have h1 : 1 ≤ 16 / ((U.card : ℚ) * p) ^ 2 * ((liveOn U ρ : ℚ) - U.card * p) ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
      nlinarith
    · exact mul_nonneg hw (by positivity)
  unfold restrProb
  calc
    _ ≤ ∑ ρ : Restr n, restrWeight p ρ *
          (16 / ((U.card : ℚ) * p) ^ 2 * ((liveOn U ρ : ℚ) - U.card * p) ^ 2) :=
        Finset.sum_le_sum (fun ρ _ => hpt ρ)
    _ = 16 / ((U.card : ℚ) * p) ^ 2 *
          ∑ ρ : Restr n, restrWeight p ρ * ((liveOn U ρ : ℚ) - U.card * p) ^ 2 := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ρ _; ring
    _ = 16 / ((U.card : ℚ) * p) ^ 2 * (U.card * p * (1 - p)) := by rw [variance_liveOn]
    _ = 16 * (1 - p) / ((U.card : ℚ) * p) := by field_simp

/-- **Lemma 10' (Chebyshev form of Tal's Lemma 10, `[P2-KUM23-CHEBYSHEV-GAP]`):** for
`0 < p ≤ 1`, `ℓ p ≥ 32`, and `j ≤ 3ℓp/4 + 1`, `W^{≥ ℓ}[F] ≤ 2 · 𝔼_{ρ ~ R_p}[W^{≥ j}[F|ρ]]`. -/
theorem tal_lem10_chebyshev {n : Nat} {p : ℚ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (F : (Fin n → Bool) → ℚ) {ℓ j : Nat} (hℓ : 32 ≤ (ℓ : ℚ) * p)
    (hj : (j : ℚ) ≤ 3 * (ℓ : ℚ) * p / 4 + 1) :
    qWeightGe F ℓ ≤
      2 * ∑ ρ : Restr n, restrWeight p ρ * qWeightGe (fun x => F (applyRestr ρ x)) j := by
  rw [tal_fact7_ge, Finset.mul_sum]
  unfold qWeightGe qWeightWhere
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum; intro U _
  have hpr0 := restrProb_nonneg hp0.le hp1 (fun ρ => j ≤ liveOn U ρ)
  have hsq := sq_nonneg (fcoef F U)
  split_ifs with hU
  · have hUq : (ℓ : ℚ) ≤ U.card := by exact_mod_cast hU
    have hℓ32 : (32 : ℚ) ≤ ℓ := by nlinarith
    have hUpos : 0 < U.card := by
      have : (0 : ℚ) < U.card := by linarith
      exact_mod_cast this
    have hjU : (j : ℚ) ≤ 3 * (U.card : ℚ) * p / 4 + 1 := by nlinarith
    have hcheb := chebyshev_liveOn_lt hp0 hp1 U hUpos j hjU
    have hc := restrProb_ge_add_lt p U j
    have hUp : (32 : ℚ) ≤ (U.card : ℚ) * p := by nlinarith
    have hhalf : 16 * (1 - p) / ((U.card : ℚ) * p) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have hge : 1 / 2 ≤ restrProb p (fun ρ => j ≤ liveOn U ρ) := by linarith
    nlinarith
  · exact mul_nonneg (by norm_num) (mul_nonneg hsq hpr0)

/-- Boolean form of **Lemma 10'**. -/
theorem tal_lem10_chebyshev_bool {n : Nat} {p : ℚ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (f : (Fin n → Bool) → Bool) {ℓ j : Nat} (hℓ : 32 ≤ (ℓ : ℚ) * p)
    (hj : (j : ℚ) ≤ 3 * (ℓ : ℚ) * p / 4 + 1) :
    fourierWeightGe f ℓ ≤
      2 * ∑ ρ : Restr n, restrWeight p ρ * fourierWeightGe (fun x => f (applyRestr ρ x)) j := by
  simp only [fourierWeightGe_eq_qWeightGe]
  exact tal_lem10_chebyshev hp0 hp1 (boolChi f) hℓ hj

/-- **Lemma 10' with the ceiling cutoff `j = ⌈3ℓp/4⌉`** (the errata's exact form). -/
theorem tal_lem10_chebyshev_ceil {n : Nat} {p : ℚ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (f : (Fin n → Bool) → Bool) {ℓ : Nat} (hℓ : 32 ≤ (ℓ : ℚ) * p) :
    fourierWeightGe f ℓ ≤
      2 * ∑ ρ : Restr n, restrWeight p ρ *
        fourierWeightGe (fun x => f (applyRestr ρ x)) (⌈3 * (ℓ : ℚ) * p / 4⌉₊) := by
  apply tal_lem10_chebyshev_bool hp0 hp1 f hℓ
  exact (Nat.ceil_lt_add_one (by positivity)).le

/-! ## Section 2: Exponentially small Fourier tails for `GC⁰(k)` (Theorem 46, LMN route) -/

/-- `P = 256 (512 (k + ⌊log₂ m⌋ + 1))^{d-1}`: Corollary 32's star probability is `1/P`
(`[P2-KUM23-E8]`, `p = 1/(256 w)` at `w = 1`). -/
def gc0InvP (k m d : Nat) : Nat :=
  256 * (512 * (k + Nat.log 2 m + 1)) ^ (d - 1)

/-- Fourier-tail period `T = 2 P (2^d - 1)` of a depth-`d`, size-`m` `GC⁰(k)` circuit. -/
def gc0Period (k m d : Nat) : Nat :=
  2 * gc0InvP k m d * (2 ^ d - 1)

/-- `0 < P`. -/
theorem gc0InvP_pos (k m d : Nat) : 0 < gc0InvP k m d := by
  unfold gc0InvP; positivity

/-- Corollary 32's rational star probability equals `1 / P`. -/
theorem cor32_p_eq (k m d : Nat) :
    (1 / 256 : ℚ) * (1 / (512 * ((k + Nat.log 2 m + 1 : ℕ) : ℚ))) ^ (d - 1) =
      1 / (gc0InvP k m d : ℚ) := by
  unfold gc0InvP
  push_cast
  rw [div_pow, one_pow]
  field_simp

private theorem three_le_two_pow_sub_one {d : Nat} (hd : 2 ≤ d) : 3 ≤ 2 ^ d - 1 := by
  have : 4 ≤ 2 ^ d :=
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
  omega

/-- The Fourier-tail period is at least `6 P ≥ 1`. -/
theorem six_mul_gc0InvP_le_gc0Period (k m : Nat) {d : Nat} (hd : 2 ≤ d) :
    6 * gc0InvP k m d ≤ gc0Period k m d := by
  have h3 := three_le_two_pow_sub_one hd
  unfold gc0Period
  calc
    6 * gc0InvP k m d = 2 * gc0InvP k m d * 3 := by ring
    _ ≤ 2 * gc0InvP k m d * (2 ^ d - 1) := Nat.mul_le_mul_left _ h3

/-- `1 ≤ T` for depth `d ≥ 2`. -/
theorem one_le_gc0Period (k m : Nat) {d : Nat} (hd : 2 ≤ d) : 1 ≤ gc0Period k m d := by
  have h := six_mul_gc0InvP_le_gc0Period k m hd
  have hP := gc0InvP_pos k m d
  omega

/-- **Kumar's Theorem 46 / Theorem 47(1) for `LayeredGC0` (LMN route, explicit constants):**
for a well-formed depth-`d ≥ 2` circuit `C : LayeredGC0 n k` with `≤ m` gates, `1 ≤ k`, `1 ≤ m`,
and every `ℓ`, `W^{≥ ℓ}[C] ≤ 32 (4d + 1) 2^k (1/2)^{⌊ℓ / T⌋}` where
`T = gc0Period k m d = 2 · 256 (512 (k + ⌊log₂ m⌋ + 1))^{d-1} · (2^d - 1)`.
Proof: Lemma 10' at `p = 1/P` (`[P2-KUM23-E8]`) with `j = ⌊ℓ/(2P)⌋ + 1 ≤ 3ℓp/4 + 1`
(`[P2-KUM23-CHEBYSHEV-GAP]`), DT vanishing, and `kumar23_cor32_layered_collapse`; the trivial
`W ≤ 1` bound covers `ℓ < 32 P`. These constants differ from Kumar's printed
`4^d 2^{-ℓ/(80w(128(k + log m))^{d-1}) + k}` (the extra `2^d - 1` comes from Theorem 31). -/
theorem kumar23_gc0_esft {n k m : Nat} (hk : 1 ≤ k) (hm : 1 ≤ m) (C : LayeredGC0 n k)
    (hwf : C.WellFormed) (hd : 2 ≤ C.depth) (hsz : C.gateCount ≤ m) (ℓ : Nat) :
    fourierWeightGe C.eval ℓ ≤
      32 * (4 * (C.depth : ℚ) + 1) * 2 ^ k * (1 / 2 : ℚ) ^ (ℓ / gc0Period k m C.depth) := by
  have hP := gc0InvP_pos k m C.depth
  have hdq : (2 : ℚ) ≤ C.depth := by exact_mod_cast hd
  have h2k : (1 : ℚ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hhalf0 : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ (ℓ / gc0Period k m C.depth) := by positivity
  by_cases hℓ : 32 * gc0InvP k m C.depth ≤ ℓ
  · have hpP := cor32_p_eq k m C.depth
    have hPq : (0 : ℚ) < gc0InvP k m C.depth := by exact_mod_cast hP
    have hp0 : (0 : ℚ) <
        (1 / 256 : ℚ) * (1 / (512 * ((k + Nat.log 2 m + 1 : ℕ) : ℚ))) ^ (C.depth - 1) := by
      rw [hpP]; positivity
    have hp1 : (1 / 256 : ℚ) * (1 / (512 * ((k + Nat.log 2 m + 1 : ℕ) : ℚ))) ^ (C.depth - 1) ≤ 1 := by
      rw [hpP, div_le_one hPq]; exact_mod_cast hP
    have hℓq : (32 : ℚ) * gc0InvP k m C.depth ≤ ℓ := by exact_mod_cast hℓ
    have hℓp : (32 : ℚ) ≤ (ℓ : ℚ) *
        ((1 / 256 : ℚ) * (1 / (512 * ((k + Nat.log 2 m + 1 : ℕ) : ℚ))) ^ (C.depth - 1)) := by
      rw [hpP, mul_one_div, le_div_iff₀ hPq]; exact hℓq
    have hDle : ((ℓ / (2 * gc0InvP k m C.depth) : ℕ) : ℚ) ≤
        (ℓ : ℚ) / (2 * (gc0InvP k m C.depth : ℚ)) := by
      have := Nat.cast_div_le (α := ℚ) (m := ℓ) (n := 2 * gc0InvP k m C.depth)
      push_cast at this; exact this
    have hj : (((ℓ / (2 * gc0InvP k m C.depth)) + 1 : ℕ) : ℚ) ≤ 3 * (ℓ : ℚ) *
        ((1 / 256 : ℚ) * (1 / (512 * ((k + Nat.log 2 m + 1 : ℕ) : ℚ))) ^ (C.depth - 1)) / 4 + 1 := by
      rw [hpP]
      have hℓ0 : (0 : ℚ) ≤ ℓ := by positivity
      have h2 : (ℓ : ℚ) / (2 * (gc0InvP k m C.depth : ℚ)) ≤
          3 * (ℓ : ℚ) * (1 / (gc0InvP k m C.depth : ℚ)) / 4 := by
        rw [div_le_iff₀ (by positivity)]
        field_simp
        nlinarith
      push_cast
      linarith
    have h10 := tal_lem10_chebyshev_bool hp0 hp1 C.eval hℓp hj
    have hdt := sum_restrWeight_fourierWeightGe_le_restrProb hp0.le hp1 C.eval
      (D := ℓ / (2 * gc0InvP k m C.depth)) (fun _ => Classical.propDecidable _)
    have hcor := kumar23_cor32_layered_collapse hk hm C hwf hd hsz
      (ℓ / (2 * gc0InvP k m C.depth))
    simp only at hcor
    have hDdiv : ℓ / (2 * gc0InvP k m C.depth) / (2 ^ C.depth - 1) =
        ℓ / gc0Period k m C.depth := by
      rw [Nat.div_div_eq_div_mul]; rfl
    rw [hDdiv] at hcor
    have hX : (0 : ℚ) ≤ (4 * (C.depth : ℚ) + 1) * (1 / 2 : ℚ) ^ (ℓ / gc0Period k m C.depth) *
        2 ^ k := by positivity
    refine le_trans h10 (le_trans (mul_le_mul_of_nonneg_left hdt (by norm_num))
      (le_trans (mul_le_mul_of_nonneg_left hcor (by norm_num)) ?_))
    nlinarith
  · have hlt : ℓ < 32 * gc0InvP k m C.depth := lt_of_not_ge hℓ
    have hT6 := six_mul_gc0InvP_le_gc0Period k m hd
    have hT1 := one_le_gc0Period k m hd
    have hq : ℓ / gc0Period k m C.depth ≤ 5 := by
      have h6 : ℓ / gc0Period k m C.depth < 6 :=
        (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
      omega
    have hpow : (1 / 32 : ℚ) ≤ (1 / 2 : ℚ) ^ (ℓ / gc0Period k m C.depth) :=
      calc
        (1 / 32 : ℚ) = (1 / 2 : ℚ) ^ 5 := by norm_num
        _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) hq
    have hW1 := fourierWeightGe_le_one C.eval ℓ
    calc
      fourierWeightGe C.eval ℓ ≤ 32 * 1 * 1 * (1 / 32) := by linarith
      _ ≤ 32 * (4 * (C.depth : ℚ) + 1) * 2 ^ k * (1 / 2 : ℚ) ^ (ℓ / gc0Period k m C.depth) := by
          gcongr
          linarith

/-- Absorbing the `2^k` prefactor into the exponent (Kumar's `(W^{≥ ℓ})^{1/k}` step, pure `ℚ`):
if `W ≤ 1` and `W ≤ A 2^k (1/2)^{⌊ℓ/T⌋}` with `A ≥ 1`, `k ≥ 1`, then `W ≤ A (1/2)^{⌊ℓ/(2kT)⌋}`. -/
theorem esft_absorb_two_pow {W A : ℚ} {k T ℓ : Nat} (hA : 1 ≤ A) (hk : 1 ≤ k) (hW1 : W ≤ 1)
    (hW : W ≤ A * 2 ^ k * (1 / 2 : ℚ) ^ (ℓ / T)) :
    W ≤ A * (1 / 2 : ℚ) ^ (ℓ / (2 * k * T)) := by
  have hdiv : ℓ / (2 * k * T) = ℓ / T / (2 * k) := by
    rw [Nat.div_div_eq_div_mul, mul_comm T]
  rw [hdiv]
  by_cases hqk : 2 * k ≤ ℓ / T
  · have hle : ℓ / T / (2 * k) ≤ ℓ / T - k := by
      have h1 : ℓ / T / (2 * k) ≤ ℓ / T / 2 := Nat.div_le_div_left (by omega) (by norm_num)
      omega
    have hsplit : (1 / 2 : ℚ) ^ (ℓ / T) * 2 ^ k = (1 / 2 : ℚ) ^ (ℓ / T - k) := by
      have hq : ℓ / T = (ℓ / T - k) + k := by omega
      conv_lhs => rw [hq]
      rw [pow_add, mul_assoc, ← mul_pow]; norm_num
    calc
      W ≤ A * 2 ^ k * (1 / 2 : ℚ) ^ (ℓ / T) := hW
      _ = A * (1 / 2 : ℚ) ^ (ℓ / T - k) := by rw [← hsplit]; ring
      _ ≤ A * (1 / 2 : ℚ) ^ (ℓ / T / (2 * k)) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hle)
            (by linarith)
  · have h0 : ℓ / T / (2 * k) = 0 := Nat.div_eq_of_lt (by omega)
    rw [h0, pow_zero, mul_one]; linarith

/-! ## Section 3: Theorem 47 (ESFT, SLTP, InfK, L1) for `LayeredGC0` -/

/-- **Kumar's Theorem 47(1) (ESFT, `2^k`-free form):**
`W^{≥ ℓ}[C] ≤ 32 (4d + 1) (1/2)^{⌊ℓ / (2kT)⌋}` with `T = gc0Period k m d`. -/
theorem kumar23_thm47_esft {n k m : Nat} (hk : 1 ≤ k) (hm : 1 ≤ m) (C : LayeredGC0 n k)
    (hwf : C.WellFormed) (hd : 2 ≤ C.depth) (hsz : C.gateCount ≤ m) (ℓ : Nat) :
    fourierWeightGe C.eval ℓ ≤
      32 * (4 * (C.depth : ℚ) + 1) * (1 / 2 : ℚ) ^ (ℓ / (2 * k * gc0Period k m C.depth)) := by
  have hdq : (2 : ℚ) ≤ C.depth := by exact_mod_cast hd
  exact esft_absorb_two_pow (by linarith) hk (fourierWeightGe_le_one C.eval ℓ)
    (kumar23_gc0_esft hk hm C hwf hd hsz ℓ)

/-- `1 ≤ 2kT`. -/
theorem one_le_two_mul_k_mul_gc0Period {k m d : Nat} (hk : 1 ≤ k) (hd : 2 ≤ d) :
    1 ≤ 2 * k * gc0Period k m d := by
  have := one_le_gc0Period k m hd
  have : 1 ≤ 2 * k := by omega
  calc
    1 = 1 * 1 := by norm_num
    _ ≤ 2 * k * gc0Period k m d := Nat.mul_le_mul (by omega) (by omega)

/-- **Kumar's Theorem 47(3) (InfK):** `Inf^ℓ[C] ≤ 64 (4d + 1) (4kT - 1)^ℓ` for `ℓ ≥ 1`. -/
theorem kumar23_thm47_infK {n k m : Nat} (hk : 1 ≤ k) (hm : 1 ≤ m) (C : LayeredGC0 n k)
    (hwf : C.WellFormed) (hd : 2 ≤ C.depth) (hsz : C.gateCount ≤ m) {ℓ : Nat} (hℓ : 1 ≤ ℓ) :
    infK C.eval ℓ ≤
      64 * (4 * (C.depth : ℚ) + 1) * (4 * (k : ℚ) * (gc0Period k m C.depth : ℚ) - 1) ^ ℓ := by
  have hdq : (2 : ℚ) ≤ C.depth := by exact_mod_cast hd
  have h := tal_lem29_floor C.eval (C := 32 * (4 * (C.depth : ℚ) + 1)) (by positivity)
    (one_le_two_mul_k_mul_gc0Period (m := m) hk hd)
    (fun d _ => kumar23_thm47_esft hk hm C hwf hd hsz d) hℓ
  have he : 2 * ((2 * k * gc0Period k m C.depth : ℕ) : ℚ) - 1 =
      4 * (k : ℚ) * (gc0Period k m C.depth : ℚ) - 1 := by push_cast; ring
  rw [he] at h
  linarith

/-- **Kumar's Theorem 47(4) (L1):** `L_{1,ℓ}[C] ≤ 64 (4d + 1) (2 (4kT - 1))^ℓ` for `ℓ ≥ 1`. -/
theorem kumar23_thm47_L1 {n k m : Nat} (hk : 1 ≤ k) (hm : 1 ≤ m) (C : LayeredGC0 n k)
    (hwf : C.WellFormed) (hd : 2 ≤ C.depth) (hsz : C.gateCount ≤ m) {ℓ : Nat} (hℓ : 1 ≤ ℓ) :
    specNormLevel C.eval ℓ ≤
      64 * (4 * (C.depth : ℚ) + 1) *
        (2 * (4 * (k : ℚ) * (gc0Period k m C.depth : ℚ) - 1)) ^ ℓ := by
  have h1 := tal_lem34 C.eval ℓ
  have h2 := kumar23_thm47_infK hk hm C hwf hd hsz hℓ
  calc
    specNormLevel C.eval ℓ ≤ 2 ^ ℓ * infK C.eval ℓ := h1
    _ ≤ 2 ^ ℓ * (64 * (4 * (C.depth : ℚ) + 1) *
          (4 * (k : ℚ) * (gc0Period k m C.depth : ℚ) - 1) ^ ℓ) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by rw [mul_pow]; ring

/-- **Kumar's Theorem 47(2) (SLTP, exact degree):** for every `q ∈ [0, 1]` and `e ≥ 1`,
`Pr_{ρ ~ R_q}[deg(C|ρ) = e] ≤ 64 (4d + 1) (4q(4kT - 1))^e`. -/
theorem kumar23_thm47_sltp_eq {n k m : Nat} (hk : 1 ≤ k) (hm : 1 ≤ m) (C : LayeredGC0 n k)
    (hwf : C.WellFormed) (hd : 2 ≤ C.depth) (hsz : C.gateCount ≤ m) {q : ℚ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) {e : Nat} (he : 1 ≤ e) :
    restrProb q (fun ρ => fdeg (fun x => C.eval (applyRestr ρ x)) = e) ≤
      64 * (4 * (C.depth : ℚ) + 1) *
        (4 * q * (4 * (k : ℚ) * (gc0Period k m C.depth : ℚ) - 1)) ^ e := by
  have hdq : (2 : ℚ) ≤ C.depth := by exact_mod_cast hd
  have h := tal_lem32 hq0 hq1 C.eval (C := 32 * (4 * (C.depth : ℚ) + 1)) (by positivity)
    (one_le_two_mul_k_mul_gc0Period (m := m) hk hd)
    (fun d _ => kumar23_thm47_esft hk hm C hwf hd hsz d) he
  have he' : 2 * ((2 * k * gc0Period k m C.depth : ℕ) : ℚ) - 1 =
      4 * (k : ℚ) * (gc0Period k m C.depth : ℚ) - 1 := by push_cast; ring
  rw [he'] at h
  linarith

/-- The Fourier degree is at most `n`. -/
theorem fdeg_le {n : Nat} (f : (Fin n → Bool) → Bool) : fdeg f ≤ n :=
  Finset.sup_le (fun S _ => by simpa using Finset.card_le_univ S)

/-- `Pr[deg(f|ρ) ≥ ℓ] = ∑_{e = ℓ}^{n} Pr[deg(f|ρ) = e]`. -/
theorem restrProb_fdeg_ge_eq_sum {n : Nat} (p : ℚ) (f : (Fin n → Bool) → Bool) (ℓ : Nat) :
    restrProb p (fun ρ => ℓ ≤ fdeg (fun x => f (applyRestr ρ x))) =
      ∑ e ∈ Finset.Icc ℓ n, restrProb p (fun ρ => fdeg (fun x => f (applyRestr ρ x)) = e) := by
  unfold restrProb
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro ρ _
  rw [Finset.sum_ite_eq]
  have hle := fdeg_le (fun x => f (applyRestr ρ x))
  by_cases h : ℓ ≤ fdeg (fun x => f (applyRestr ρ x))
  · simp [Finset.mem_Icc, h, hle]
  · simp [Finset.mem_Icc, h]

/-- **Kumar's Theorem 47(2) (SLTP, tail form):** if `r = 4q(4kT - 1) ≤ 1/2`, then for `ℓ ≥ 1`,
`Pr_{ρ ~ R_q}[deg(C|ρ) ≥ ℓ] ≤ 128 (4d + 1) r^ℓ`. -/
theorem kumar23_thm47_sltp {n k m : Nat} (hk : 1 ≤ k) (hm : 1 ≤ m) (C : LayeredGC0 n k)
    (hwf : C.WellFormed) (hd : 2 ≤ C.depth) (hsz : C.gateCount ≤ m) {q : ℚ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (hr : 4 * q * (4 * (k : ℚ) * (gc0Period k m C.depth : ℚ) - 1) ≤ 1 / 2)
    {ℓ : Nat} (hℓ : 1 ≤ ℓ) :
    restrProb q (fun ρ => ℓ ≤ fdeg (fun x => C.eval (applyRestr ρ x))) ≤
      128 * (4 * (C.depth : ℚ) + 1) *
        (4 * q * (4 * (k : ℚ) * (gc0Period k m C.depth : ℚ) - 1)) ^ ℓ := by
  have hdq : (2 : ℚ) ≤ C.depth := by exact_mod_cast hd
  have hT1 : (1 : ℚ) ≤ (gc0Period k m C.depth : ℚ) := by
    exact_mod_cast one_le_gc0Period k m hd
  have hkq : (1 : ℚ) ≤ k := by exact_mod_cast hk
  have hr0 : 0 ≤ 4 * q * (4 * (k : ℚ) * (gc0Period k m C.depth : ℚ) - 1) := by
    apply mul_nonneg (by linarith); nlinarith
  rw [restrProb_fdeg_ge_eq_sum]
  calc
    _ ≤ ∑ e ∈ Finset.Icc ℓ n, 64 * (4 * (C.depth : ℚ) + 1) *
          (4 * q * (4 * (k : ℚ) * (gc0Period k m C.depth : ℚ) - 1)) ^ e := by
        apply Finset.sum_le_sum; intro e he
        exact kumar23_thm47_sltp_eq hk hm C hwf hd hsz hq0 hq1
          (le_trans hℓ (Finset.mem_Icc.mp he).1)
    _ = 64 * (4 * (C.depth : ℚ) + 1) * ∑ e ∈ Finset.Icc ℓ n,
          (4 * q * (4 * (k : ℚ) * (gc0Period k m C.depth : ℚ) - 1)) ^ e := by
        rw [Finset.mul_sum]
    _ ≤ 64 * (4 * (C.depth : ℚ) + 1) *
          (2 * (4 * q * (4 * (k : ℚ) * (gc0Period k m C.depth : ℚ) - 1)) ^ ℓ) :=
        mul_le_mul_of_nonneg_left (sum_Icc_pow_le_two_mul hr0 hr ℓ n) (by positivity)
    _ = _ := by ring

/-! ## Section 4: Theorem 50 for `LayeredGC0` with the strengthened hypothesis `[P2-KUM23-E9]` -/

/-- **Kumar's Theorem 50 for `LayeredGC0` (explicit pure-`ℚ` form, `[P2-KUM23-E9]`):** let
`T = gc0Period k m d`, `λ ∈ ℕ`, and `δ ≥ 0` with the cube-form strengthened hypothesis
`1024 k^3 T^3 λ ≤ n`, together with `64 k^2 T^2 ≤ δ^2 n` (i.e. `δ ≥ 8kT/√n`) and
`32 (4d + 1) 2^{-λ} ≤ δ^2`. Then for every symmetric `g`,
`|corr(C, g)| ≤ |ĝ(∅)| + (128 (4d + 1) + 1) δ`. -/
theorem kumar23_thm50_gc0 {n k m : Nat} (hk : 1 ≤ k) (hm : 1 ≤ m) (C : LayeredGC0 n k)
    (hwf : C.WellFormed) (hd : 2 ≤ C.depth) (hsz : C.gateCount ≤ m)
    (g : (Fin n → Bool) → Bool) (hg : IsSymmetricFn g) (lam : Nat) {δ : ℚ} (hδ0 : 0 ≤ δ)
    (hcube : 1024 * (k : ℚ) ^ 3 * (gc0Period k m C.depth : ℚ) ^ 3 * (lam : ℚ) ≤ n)
    (hδn : 64 * (k : ℚ) ^ 2 * (gc0Period k m C.depth : ℚ) ^ 2 ≤ δ ^ 2 * n)
    (hδlam : 32 * (4 * (C.depth : ℚ) + 1) * (1 / 2 : ℚ) ^ lam ≤ δ ^ 2) :
    |corr C.eval g| ≤ |fourierQ g ∅| + (128 * (4 * (C.depth : ℚ) + 1) + 1) * δ := by
  set T := gc0Period k m C.depth with hT
  have hdq : (2 : ℚ) ≤ C.depth := by exact_mod_cast hd
  have hT1 : 1 ≤ T := one_le_gc0Period k m hd
  have hTq : (1 : ℚ) ≤ T := by exact_mod_cast hT1
  have hkq : (1 : ℚ) ≤ k := by exact_mod_cast hk
  have h2kT : 0 < 2 * k * T := by
    have := one_le_two_mul_k_mul_gc0Period (m := m) hk hd; rw [← hT] at this; omega
  set K : ℚ := 2 * (4 * (k : ℚ) * (T : ℚ) - 1) with hK
  have hK0 : 0 < K := by rw [hK]; nlinarith
  have hK8 : K ≤ 8 * (k : ℚ) * T := by rw [hK]; linarith
  have hKsq : K ^ 2 ≤ 64 * (k : ℚ) ^ 2 * (T : ℚ) ^ 2 := by
    have : K ^ 2 ≤ (8 * (k : ℚ) * T) ^ 2 := pow_le_pow_left₀ hK0.le hK8 2
    nlinarith
  have hL1 : ∀ ℓ, 1 ≤ ℓ → ℓ < 2 * k * T * lam →
      specNormLevel C.eval ℓ ≤ 64 * (4 * (C.depth : ℚ) + 1) * K ^ ℓ :=
    fun ℓ hℓ _ => kumar23_thm47_L1 hk hm C hwf hd hsz hℓ
  have hLdiv : 2 * k * T * lam / (2 * k * T) = lam := Nat.mul_div_cancel_left lam h2kT
  have hW : fourierWeightGe C.eval (2 * k * T * lam) ≤ δ ^ 2 := by
    have := kumar23_thm47_esft hk hm C hwf hd hsz (2 * k * T * lam)
    rw [← hT, hLdiv] at this
    linarith
  have hn : 8 * K ^ 2 * ((2 * k * T * lam : ℕ) : ℚ) ≤ n := by
    push_cast
    have hlam : (0 : ℚ) ≤ lam := by positivity
    have : 8 * K ^ 2 * (2 * (k : ℚ) * T * lam) ≤
        8 * (64 * (k : ℚ) ^ 2 * (T : ℚ) ^ 2) * (2 * (k : ℚ) * T * lam) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    nlinarith
  have hδ : K ^ 2 ≤ δ ^ 2 * n := le_trans hKsq hδn
  have h := corr_symmetric_le C.eval g hg (B := 64 * (4 * (C.depth : ℚ) + 1)) (by positivity)
    hK0 hδ0 hδ0 hL1 hW hn hδ
  linarith

end PNP.Kumar23FourierSpectrumCore
