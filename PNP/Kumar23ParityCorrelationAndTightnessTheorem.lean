/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.Hastad14OptimalParityCorrelationTheorem
import PNP.Kumar23MultiSwitchingAndDepthCollapseCore

/-!
# Kumar (2023) `GC⁰(k)` Parity Correlation, Size Lower Bounds, and Switching-Lemma Tightness

This module derives the parity correlation bounds and the matching switching-lemma tightness witness
of Vinayak M. Kumar (*"Tight Correlation Bounds for Circuits Between AC⁰ and TC⁰"*, CCC 2023,
`https://doi.org/10.4230/LIPIcs.CCC.2023.18`) from the depth-collapse theorem `Cor 32` proved in
`Kumar23MultiSwitchingAndDepthCollapseCore`:

1. **`Thm 33` and `Cor 34` (`Section 1`):**
   - `abs_corr_parity_le_restr`: the law-of-total-expectation split of `|corr f PARITY|` into
     `Pr[stars ρ ≤ T] + Pr[¬ HasDTDepth f ρ T]` (shallow trees are uncorrelated with parity).
   - `kumar23_thm33_parity_correlation`: every well-formed depth-`d` (`2 ≤ d`) `GC⁰(k)` circuit with
     `1 ≤ k` and at most `m` gates satisfies
     `|corr C PARITY| ≤ (4d + 2) · 2^k · 2^{-⌊⌊n / (4q)⌋ / (2^d - 1)⌋}` with
     `q = 256 · (512 (k + log m + 1))^{d-1}` (the `[P2-KUM23-E8]` rate `p = 1/(256w)`).
   - DAG and `k = 1` (`AC⁰`) specializations, and `kumar23_cor34_parity_size_lb`: exact computation
     of `PARITY_n` forces `n < 4q (2^d - 1)(k + d + 3)`.
2. **`Thm 52` with `[KUM23-E4]` (`Section 2`):**
   - `restrProb_liveSet_eq` and `restrProb_liveOn_eq`: exact binomial law of the live coordinates of
     a subset under `R_p`, and the lower tail `Pr[t ≤ liveOn U ρ] ≥ (1/2) (|U| p / t)^t`.
   - `parityBlockNode k w`: an explicit `G(k) ◦ AND_w` node (`parityCutoffG` over the odd minterms of
     `k` blocks of `w` variables) computing `PARITY_{kw}` exactly.
   - `kumar23_thm52_switching_tightness`: the sharp universal bound
     `Pr[DT(C|ρ) ≥ t] ≥ (1/2) (kwp/t)^t` for `1 ≤ t ≤ kw` and `2kwp ≤ 1`, its scoped form
     `(1/2) 2^{k/2} (pw/2)^t` for `k/2 ≤ t ≤ k`, and `kumar23_thm52_printed_bound_refuted`, which
     shows the printed bound `2^{k/2} (pw/2)^t` fails at `k = 4, w = 2, p = 1/20, t = 8`.
3. **`Thm 54` at depth `2` (`Section 3`):** `PARITY_{kw}` is computed by a depth-2
   `GC⁰(k) ◦ AND_w` circuit with at most `k · 2^w` bottom terms.

The general-depth `Thm 54` and `Thm 55` constructions live in `Kumar23BlockParityTightnessCore`,
and the Fourier-spectrum theorems `Thm 46`, `47`, and `50` live in `Kumar23FourierSpectrumCore`.
-/

set_option autoImplicit false

namespace PNP.Kumar23ParityCorrelationAndTightnessTheorem

open scoped BigOperators
open PNP.Hastad14CommonDecisionTreeCore
open PNP.Hastad14CircuitCollapseCore
open PNP.Hastad14OptimalParityCorrelationTheorem
open PNP.Kumar23GC0AndLTFBalanceCore
open PNP.Kumar23MultiSwitchingAndDepthCollapseCore

/-! ## Section 1: `Thm 33` Parity Correlation and `Cor 34` Size Lower Bound -/

/-- Every Boolean function is perfectly correlated with itself: `corr f f = 1`. -/
theorem kumar23_corr_self {n : Nat} (f : (Fin n → Bool) → Bool) : corr f f = 1 := by
  unfold corr
  have hsum : ∑ x : Fin n → Bool, chi (xor (f x) (f x)) = (2 : ℚ) ^ n := by
    have heq : ∀ x : Fin n → Bool, chi (xor (f x) (f x)) = 1 := by
      intro x; rw [Bool.xor_self]; rfl
    simp only [heq, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
      Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast; rfl
  rw [hsum, div_self (by positivity : (2 : ℚ) ^ n ≠ 0)]

/-- A restriction under which `PARITY_n` has a decision tree of depth `≤ s` leaves at most `s` live
variables. -/
theorem stars_le_of_hasDTDepth_parity {n s : Nat} {ρ : Restr n}
    (hdt : HasDTDepth parityFn ρ s) : stars ρ ≤ s := by
  by_contra hlt
  have hz := corr_zero_of_hasDTDepth_lt_stars hdt (by omega)
  rw [kumar23_corr_self] at hz
  exact one_ne_zero hz

/-- **Law-of-total-expectation split:** for every `0 ≤ p ≤ 1`, depth threshold `T`, and Boolean
`f`, `|corr f PARITY| ≤ Pr_{ρ ~ R_p}[stars ρ ≤ T] + Pr_{ρ ~ R_p}[¬ HasDTDepth f ρ T]`. -/
theorem abs_corr_parity_le_restr {n T : Nat} {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : (Fin n → Bool) → Bool) :
    |corr f parityFn| ≤ restrProb p (fun ρ : Restr n => stars ρ ≤ T) +
      @restrProb n p (fun ρ => ¬ HasDTDepth f ρ T) (fun _ => Classical.propDecidable _) := by
  rw [corr_eq_sum_restrWeight p f parityFn]
  have h1 := Finset.abs_sum_le_sum_abs
    (fun ρ : Restr n => restrWeight p ρ *
      corr (fun x => f (applyRestr ρ x)) (fun x => parityFn (applyRestr ρ x)))
    Finset.univ
  refine le_trans h1 ?_
  unfold restrProb
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro ρ _
  have hw := restrWeight_nonneg hp0 hp1 ρ
  rw [abs_mul, abs_of_nonneg hw]
  have hle1 := abs_corr_le_one (fun x => f (applyRestr ρ x)) (fun x => parityFn (applyRestr ρ x))
  have hnn2 : 0 ≤ @ite ℚ (¬ HasDTDepth f ρ T) (Classical.propDecidable _) (restrWeight p ρ) 0 := by
    by_cases h : ¬ HasDTDepth f ρ T <;> simp [h, hw]
  by_cases hst : stars ρ ≤ T
  · simp only [hst, ↓reduceIte]
    nlinarith
  · by_cases hdt : HasDTDepth f ρ T
    · have hz := corr_zero_of_hasDTDepth_lt_stars hdt (by omega)
      rw [hz, abs_zero, mul_zero]
      have hnn1 : 0 ≤ if stars ρ ≤ T then restrWeight p ρ else 0 := by simp [hst]
      linarith
    · have hite2 : @ite ℚ (¬ HasDTDepth f ρ T) (Classical.propDecidable _)
          (restrWeight p ρ) 0 = restrWeight p ρ := by simp [hdt]
      simp only [hst, ↓reduceIte, zero_add]
      rw [hite2]
      nlinarith

/-- Inverse survival rate `q = 256 · (512 (k + log₂ m + 1))^{d-1}` of the `Cor 32` restriction
(`p = 1/q`, matching the `[P2-KUM23-E8]` base rate `1/(256 w)` at bottom width `w = 1`). -/
def kumar23Q (k m d : Nat) : Nat := 256 * (512 * (k + Nat.log 2 m + 1)) ^ (d - 1)

/-- Correlation exponent `⌊⌊n / (4q)⌋ / (2^d - 1)⌋` of `Thm 33`. -/
def kumar23CorrExp (n d k m : Nat) : Nat := n / (4 * kumar23Q k m d) / (2 ^ d - 1)

/-- `1 ≤ kumar23Q k m d`. -/
theorem one_le_kumar23Q (k m d : Nat) : 1 ≤ kumar23Q k m d := by
  unfold kumar23Q
  have : 1 ≤ (512 * (k + Nat.log 2 m + 1)) ^ (d - 1) := Nat.one_le_pow _ _ (by omega)
  omega

private theorem restrProb_le_of_eq {n : Nat} {p p' B : ℚ} {P : Restr n → Prop}
    (dP : DecidablePred P) (hp : p = p') (hB : @restrProb n p' P dP ≤ B) :
    @restrProb n p P dP ≤ B := by
  subst hp; exact hB

/-- **`Kumar '23` Theorem 33 (`GC⁰(k)` Parity Correlation, `[KUM23-E2]` and `[P2-KUM23-E8]`):**
for every well-formed `C : LayeredGC0 n k` with `1 ≤ k`, `2 ≤ C.depth`, and `C.gateCount ≤ m`
(`1 ≤ m`), `|corr C PARITY_n| ≤ (4d + 2) · 2^k · 2^{-kumar23CorrExp n d k m}`, i.e.
`2^{-Ω(n / (k + log m)^{d-1}) + k}` for constant `d`. -/
theorem kumar23_thm33_parity_correlation {n k m : Nat} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (C : LayeredGC0 n k) (hwf : C.WellFormed) (hd : 2 ≤ C.depth) (hsz : C.gateCount ≤ m) :
    |corr C.eval parityFn| ≤
      (4 * (C.depth : ℚ) + 2) * (2 : ℚ) ^ k * (1 / 2 : ℚ) ^ kumar23CorrExp n C.depth k m := by
  let q := kumar23Q k m C.depth
  let T := n / (4 * q)
  have hq_pos : 1 ≤ q := one_le_kumar23Q k m C.depth
  have hq_q : (1 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq_pos
  have hp_eq : (1 / (q : ℚ)) =
      (1 / 256 : ℚ) * (1 / (512 * ((k + Nat.log 2 m + 1 : Nat) : ℚ))) ^ (C.depth - 1) := by
    dsimp only [q, kumar23Q]
    push_cast
    rw [div_pow, one_pow]
    field_simp
  have hp0 : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
  have hp1 : 1 / (q : ℚ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hq_q
  have hsplit := abs_corr_parity_le_restr (T := T) hp0 hp1 C.eval
  have hstars : restrProb (1 / (q : ℚ)) (fun ρ : Restr n => stars ρ ≤ T) ≤ (1 / 2 : ℚ) ^ T := by
    apply binomial_stars_lower_tail hq_pos
    have : 4 * T * q = T * (4 * q) := by ring
    rw [this]
    exact Nat.div_mul_le_self n (4 * q)
  have hdt := kumar23_cor32_layered_collapse hk hm C hwf hd hsz T
  dsimp only at hdt
  have hdt' : @restrProb n (1 / (q : ℚ)) (fun ρ => ¬ HasDTDepth C.eval ρ T)
      (fun _ => Classical.propDecidable _) ≤
      (4 * (C.depth : ℚ) + 1) * (1 / 2 : ℚ) ^ (T / (2 ^ C.depth - 1)) * (2 : ℚ) ^ k :=
    restrProb_le_of_eq _ hp_eq hdt
  have hE : kumar23CorrExp n C.depth k m = T / (2 ^ C.depth - 1) := rfl
  rw [hE]
  have hpowT : (1 / 2 : ℚ) ^ T ≤ (1 / 2 : ℚ) ^ (T / (2 ^ C.depth - 1)) * (2 : ℚ) ^ k := by
    have h1 : (1 / 2 : ℚ) ^ T ≤ (1 / 2 : ℚ) ^ (T / (2 ^ C.depth - 1)) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.div_le_self _ _)
    have h2 : (1 : ℚ) ≤ (2 : ℚ) ^ k := one_le_pow₀ (by norm_num)
    have h3 : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ (T / (2 ^ C.depth - 1)) := by positivity
    nlinarith
  nlinarith

/-- **`Thm 33` for `GC⁰(k)` DAGs:** every well-formed `C : GC0Dag n k` (`1 ≤ k`) of depth `≤ d`
(`2 ≤ d`) with at most `s ≥ 1` gates satisfies
`|corr C PARITY_n| ≤ (4d + 2) · 2^k · 2^{-kumar23CorrExp n d k (d s)}` (via `GC0Dag.toLayered`). -/
theorem kumar23_thm33_gc0dag_parity_correlation {n k s d : Nat} (hk : 1 ≤ k) (hs : 1 ≤ s)
    (hd : 2 ≤ d) (C : GC0Dag n k) (hwf : C.WellFormed) (hdep : C.depth ≤ d)
    (hsz : C.gateCount ≤ s) :
    |corr C.eval parityFn| ≤
      (4 * (d : ℚ) + 2) * (2 : ℚ) ^ k * (1 / 2 : ℚ) ^ kumar23CorrExp n d k (d * s) := by
  have hdl : (C.toLayered hk d).depth = d := GC0Dag.toLayered_depth hk d C
  have hL := kumar23_thm33_parity_correlation hk (m := d * s) (Nat.mul_pos (by omega) hs)
    (C.toLayered hk d) (GC0Dag.toLayered_wellFormed hk C hwf hdep) (by rw [hdl]; exact hd)
    (by rw [GC0Dag.toLayered_gateCount hk d C]; exact Nat.mul_le_mul_left d hsz)
  rw [hdl] at hL
  have hev : (C.toLayered hk d).eval = C.eval := funext (fun x => GC0Dag.toLayered_eval hk C hwf hdep x)
  rw [hev] at hL
  exact hL

/-- **`Thm 33` at `k = 1` (`AC⁰` specialization):** every well-formed depth-`≤ d` (`2 ≤ d`)
`AC0Dag` of size `≤ s` (`1 ≤ s`) satisfies
`|corr C PARITY_n| ≤ (4d + 2) · 2 · 2^{-kumar23CorrExp n d 1 (d s)}`, recovering Håstad's
`2^{-Ω(n / (log s)^{d-1})}` regime through `AC⁰ ⊆ GC⁰(1)`. -/
theorem kumar23_thm33_ac0_specialization {n s d : Nat} (hs : 1 ≤ s) (hd : 2 ≤ d)
    (C : AC0Dag n) (hwf : C.WellFormed) (hdep : C.depth ≤ d) (hsz : C.size ≤ s) :
    |corr C.eval parityFn| ≤
      (4 * (d : ℚ) + 2) * 2 * (1 / 2 : ℚ) ^ kumar23CorrExp n d 1 (d * s) := by
  have h1 : (1 : Nat) ≤ 1 := le_refl 1
  have hG := kumar23_thm33_gc0dag_parity_correlation h1 hs hd (ac0DagToGC0Dag h1 C)
    (ac0DagToGC0Dag_wellFormed h1 C hwf) (by rw [ac0DagToGC0Dag_depth]; exact hdep)
    (by rw [ac0DagToGC0Dag_gateCount]; exact hsz)
  have hev : (ac0DagToGC0Dag (k := 1) h1 C).eval = C.eval :=
    funext (fun x => ac0DagToGC0Dag_eval h1 C x)
  rw [hev, pow_one] at hG
  exact hG

private theorem succ_le_two_pow : ∀ d : Nat, d + 1 ≤ 2 ^ d
  | 0 => le_refl 1
  | d + 1 => by
      have ih := succ_le_two_pow d
      rw [pow_succ]
      omega

/-- **`Kumar '23` Corollary 34 (`1 ≤ k`, `2 ≤ d`):** if a well-formed depth-`d` `GC⁰(k)` circuit
with at most `m ≥ 1` gates computes `PARITY_n` exactly, then
`kumar23CorrExp n d k m ≤ k + d + 2` and hence `n < 4q (2^d - 1)(k + d + 3)` with
`q = kumar23Q k m d`, i.e. `m ≥ 2^{Ω((n/k)^{1/(d-1)})}` whenever `k ≤ c n^{1/d}`. -/
theorem kumar23_cor34_parity_size_lb {n k m : Nat} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (C : LayeredGC0 n k) (hwf : C.WellFormed) (hd : 2 ≤ C.depth) (hsz : C.gateCount ≤ m)
    (hexact : ∀ x, C.eval x = parityFn x) :
    kumar23CorrExp n C.depth k m ≤ k + C.depth + 2 ∧
    n < 4 * kumar23Q k m C.depth * (2 ^ C.depth - 1) * (k + C.depth + 3) := by
  have hcorr : corr C.eval parityFn = 1 := by
    have : C.eval = parityFn := funext hexact
    rw [this]
    exact kumar23_corr_self parityFn
  have hb := kumar23_thm33_parity_correlation hk hm C hwf hd hsz
  rw [hcorr, abs_one] at hb
  have h2E : (2 : ℚ) ^ kumar23CorrExp n C.depth k m ≤ (4 * (C.depth : ℚ) + 2) * (2 : ℚ) ^ k := by
    have hinv : (2 : ℚ) ^ kumar23CorrExp n C.depth k m *
        (1 / 2 : ℚ) ^ kumar23CorrExp n C.depth k m = 1 := by
      rw [← mul_pow]; norm_num
    have hpos : (0 : ℚ) ≤ (2 : ℚ) ^ kumar23CorrExp n C.depth k m := by positivity
    nlinarith
  have hnat : 2 ^ kumar23CorrExp n C.depth k m ≤ (4 * C.depth + 2) * 2 ^ k := by
    exact_mod_cast h2E
  have hE : kumar23CorrExp n C.depth k m ≤ k + C.depth + 2 := by
    by_contra hlt
    have hge : k + C.depth + 3 ≤ kumar23CorrExp n C.depth k m := by omega
    have h1 : 2 ^ (k + C.depth + 3) ≤ 2 ^ kumar23CorrExp n C.depth k m :=
      Nat.pow_le_pow_right (by norm_num) hge
    have h3 : 2 ^ (k + C.depth + 3) = 8 * 2 ^ C.depth * 2 ^ k := by
      rw [pow_add, pow_add]; ring
    have h4 : (4 * C.depth + 2) * 2 ^ k < 8 * 2 ^ C.depth * 2 ^ k := by
      have hA : 0 < 2 ^ k := by positivity
      have := succ_le_two_pow C.depth
      nlinarith
    exact lt_irrefl _ (lt_of_le_of_lt (le_trans (h3 ▸ h1) hnat) h4)
  refine ⟨hE, ?_⟩
  have hD : 0 < 2 ^ C.depth - 1 := by
    have := succ_le_two_pow C.depth
    omega
  have hlt : kumar23CorrExp n C.depth k m < k + C.depth + 3 := by omega
  have h1 : n / (4 * kumar23Q k m C.depth) < (k + C.depth + 3) * (2 ^ C.depth - 1) :=
    (Nat.div_lt_iff_lt_mul hD).mp hlt
  have hq4 : 0 < 4 * kumar23Q k m C.depth := by
    have := one_le_kumar23Q k m C.depth
    omega
  have h2 := (Nat.div_lt_iff_lt_mul hq4).mp h1
  calc n < (k + C.depth + 3) * (2 ^ C.depth - 1) * (4 * kumar23Q k m C.depth) := h2
    _ = 4 * kumar23Q k m C.depth * (2 ^ C.depth - 1) * (k + C.depth + 3) := by ring

/-! ## Section 2: Exact Binomial Law of Live Coordinates and `Thm 52` (`[KUM23-E4]`) -/

/-- **Exact live-set law under `R_p`:** for `S ⊆ U`, the probability that the live coordinates
inside `U` are exactly `S` equals `p^{|S|} (1 - p)^{|U| - |S|}`. -/
theorem restrProb_liveSet_eq {n : Nat} (p : ℚ) (U S : Finset (Fin n)) (hSU : S ⊆ U) :
    restrProb p (fun ρ : Restr n => U.filter (fun i => ρ i = none) = S) =
      p ^ S.card * (1 - p) ^ (U.card - S.card) := by
  let g : Fin n → Option Bool → ℚ := fun i o =>
    if i ∈ U then (if (o = none ↔ i ∈ S) then 1 else 0) else 1
  have hind : ∀ ρ : Restr n,
      (if U.filter (fun i => ρ i = none) = S then (1 : ℚ) else 0) = ∏ i, g i (ρ i) := by
    intro ρ
    by_cases hE : U.filter (fun i => ρ i = none) = S
    · simp only [hE, ↓reduceIte]
      symm
      apply Finset.prod_eq_one
      intro i _
      dsimp only [g]
      by_cases hiU : i ∈ U
      · have hiff : (ρ i = none ↔ i ∈ S) := by
          rw [← hE, Finset.mem_filter]
          exact ⟨fun h => ⟨hiU, h⟩, fun h => h.2⟩
        simp [hiU, hiff]
      · simp [hiU]
    · simp only [hE, ↓reduceIte]
      symm
      have hex : ∃ i ∈ U, ¬ (ρ i = none ↔ i ∈ S) := by
        by_contra hall
        push Not at hall
        apply hE
        ext i
        constructor
        · intro hi
          rw [Finset.mem_filter] at hi
          exact (hall i hi.1).mp hi.2
        · intro hi
          exact Finset.mem_filter.mpr ⟨hSU hi, (hall i (hSU hi)).mpr hi⟩
      obtain ⟨i, hiU, hi⟩ := hex
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [g, hiU, hi]
  have hps := Fintype.prod_sum (fun (i : Fin n) (o : Option Bool) => coordWeight p o * g i o)
  have hcoord : ∀ i : Fin n, ∑ o : Option Bool, coordWeight p o * g i o =
      if i ∈ U then (if i ∈ S then p else 1 - p) else 1 := by
    intro i
    by_cases hiU : i ∈ U <;> by_cases hiS : i ∈ S <;>
      simp [g, hiU, hiS, Fintype.sum_option, coordWeight] <;> ring
  unfold restrProb
  calc ∑ ρ : Restr n, (if U.filter (fun i => ρ i = none) = S then restrWeight p ρ else 0)
      = ∑ ρ : Restr n, ∏ i, coordWeight p (ρ i) * g i (ρ i) := by
        apply Finset.sum_congr rfl
        intro ρ _
        rw [Finset.prod_mul_distrib, ← restrWeight_eq_prod, ← hind ρ]
        split_ifs <;> ring
    _ = ∏ i : Fin n, ∑ o : Option Bool, coordWeight p o * g i o := hps.symm
    _ = ∏ i : Fin n, (if i ∈ U then (if i ∈ S then p else 1 - p) else 1) :=
        Finset.prod_congr rfl (fun i _ => hcoord i)
    _ = ∏ i ∈ U, (if i ∈ S then p else 1 - p) := by
        rw [← Finset.prod_filter]
        congr 1
        ext i
        simp
    _ = p ^ S.card * (1 - p) ^ (U.card - S.card) := by
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
        have hfS : U.filter (fun i => i ∈ S) = S := by
          ext i
          simp only [Finset.mem_filter]
          exact ⟨fun h => h.2, fun h => ⟨hSU h, h⟩⟩
        have hcard := Finset.card_filter_add_card_filter_not (s := U) (p := fun i => i ∈ S)
        rw [hfS] at hcard ⊢
        rw [show (U.filter (fun i => i ∉ S)).card = U.card - S.card by omega]

/-- **Exact binomial law of `liveOn U ρ` under `R_p`:**
`Pr[liveOn U ρ = t] = C(|U|, t) p^t (1 - p)^{|U| - t}`. -/
theorem restrProb_liveOn_eq {n : Nat} (p : ℚ) (U : Finset (Fin n)) (t : Nat) :
    restrProb p (fun ρ : Restr n => liveOn U ρ = t) =
      (U.card.choose t : ℚ) * p ^ t * (1 - p) ^ (U.card - t) := by
  unfold restrProb
  have hsplit : ∀ ρ : Restr n, (if liveOn U ρ = t then restrWeight p ρ else 0) =
      ∑ S ∈ U.powersetCard t,
        (if U.filter (fun i => ρ i = none) = S then restrWeight p ρ else 0) := by
    intro ρ
    rw [Finset.sum_ite_eq]
    have hiff : liveOn U ρ = t ↔ U.filter (fun i => ρ i = none) ∈ U.powersetCard t := by
      rw [Finset.mem_powersetCard]
      exact ⟨fun h => ⟨Finset.filter_subset _ _, h⟩, fun h => h.2⟩
    by_cases h : liveOn U ρ = t
    · simp only [h, hiff.mp h, ↓reduceIte]
    · have h' : U.filter (fun i => ρ i = none) ∉ U.powersetCard t := fun h' => h (hiff.mpr h')
      simp only [h, h', ↓reduceIte]
  calc ∑ ρ : Restr n, (if liveOn U ρ = t then restrWeight p ρ else 0)
      = ∑ ρ : Restr n, ∑ S ∈ U.powersetCard t,
          (if U.filter (fun i => ρ i = none) = S then restrWeight p ρ else 0) :=
        Finset.sum_congr rfl (fun ρ _ => hsplit ρ)
    _ = ∑ S ∈ U.powersetCard t, ∑ ρ : Restr n,
          (if U.filter (fun i => ρ i = none) = S then restrWeight p ρ else 0) := Finset.sum_comm
    _ = ∑ _S ∈ U.powersetCard t, (p ^ t * (1 - p) ^ (U.card - t)) := by
        apply Finset.sum_congr rfl
        intro S hS
        obtain ⟨hSU, hcard⟩ := Finset.mem_powersetCard.mp hS
        have h := restrProb_liveSet_eq p U S hSU
        unfold restrProb at h
        rw [h, hcard]
    _ = (U.card.choose t : ℚ) * p ^ t * (1 - p) ^ (U.card - t) := by
        rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
        ring

private theorem one_sub_pow_ge {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ m : Nat, 1 - (m : ℚ) * p ≤ (1 - p) ^ m
  | 0 => by simp
  | m + 1 => by
      have ih := one_sub_pow_ge hp0 hp1 m
      have h1p : 0 ≤ 1 - p := by linarith
      have hmul := mul_le_mul_of_nonneg_right ih h1p
      rw [pow_succ]
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg m : (0 : ℚ) ≤ m) (mul_nonneg hp0 hp0)]

private theorem pow_le_choose_mul_pow {N t : Nat} (ht : t ≤ N) : N ^ t ≤ N.choose t * t ^ t := by
  have hN : N ^ t = ∏ _i ∈ Finset.range t, N := by rw [Finset.prod_const, Finset.card_range]
  have hT : t ^ t = ∏ _i ∈ Finset.range t, t := by rw [Finset.prod_const, Finset.card_range]
  have hprod : N ^ t * t.descFactorial t ≤ N.descFactorial t * t ^ t := by
    rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range, hN, hT,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod
    intro i hi
    have hit : i < t := Finset.mem_range.mp hi
    obtain ⟨a, ha⟩ : ∃ a, t = i + a := ⟨t - i, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, N = i + b := ⟨N - i, by omega⟩
    have hab : a ≤ b := by omega
    rw [ha, hb, show i + a - i = a by omega, show i + b - i = b by omega]
    nlinarith [Nat.mul_le_mul_left i hab]
  rw [Nat.descFactorial_self, Nat.descFactorial_eq_factorial_mul_choose] at hprod
  have h2 : t.factorial * N ^ t ≤ t.factorial * (N.choose t * t ^ t) := by
    calc t.factorial * N ^ t = N ^ t * t.factorial := by ring
      _ ≤ t.factorial * N.choose t * t ^ t := hprod
      _ = t.factorial * (N.choose t * t ^ t) := by ring
  exact Nat.le_of_mul_le_mul_left h2 (Nat.factorial_pos t)

/-- **Binomial lower tail:** for `1 ≤ t ≤ |U|` and `2 |U| p ≤ 1`,
`Pr_{ρ ~ R_p}[t ≤ liveOn U ρ] ≥ (1/2) (|U| p / t)^t`. -/
theorem restrProb_liveOn_ge_lower {n : Nat} {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (U : Finset (Fin n)) {t : Nat} (ht1 : 1 ≤ t) (htU : t ≤ U.card)
    (hsmall : 2 * (U.card : ℚ) * p ≤ 1) :
    (1 / 2 : ℚ) * ((U.card : ℚ) * p / t) ^ t ≤
      restrProb p (fun ρ : Restr n => t ≤ liveOn U ρ) := by
  have hmono : restrProb p (fun ρ : Restr n => liveOn U ρ = t) ≤
      restrProb p (fun ρ : Restr n => t ≤ liveOn U ρ) :=
    restrProb_mono hp0 hp1 (fun ρ h => le_of_eq h.symm)
  rw [restrProb_liveOn_eq] at hmono
  refine le_trans ?_ hmono
  have htpos : (0 : ℚ) < (t : ℚ) := by exact_mod_cast ht1
  have hch : ((U.card : ℚ) / t) ^ t ≤ (U.card.choose t : ℚ) := by
    have h := pow_le_choose_mul_pow htU
    rw [div_pow, div_le_iff₀ (by positivity)]
    exact_mod_cast h
  have h1p : (1 / 2 : ℚ) ≤ (1 - p) ^ (U.card - t) := by
    have hb := one_sub_pow_ge hp0 hp1 (U.card - t)
    have hc : ((U.card - t : Nat) : ℚ) ≤ U.card := by exact_mod_cast Nat.sub_le _ _
    nlinarith
  have hrw : ((U.card : ℚ) * p / t) ^ t = ((U.card : ℚ) / t) ^ t * p ^ t := by
    rw [show (U.card : ℚ) * p / t = ((U.card : ℚ) / t) * p by ring, mul_pow]
  rw [hrw]
  have hA : (0 : ℚ) ≤ ((U.card : ℚ) / t) ^ t * p ^ t := by positivity
  calc (1 / 2 : ℚ) * (((U.card : ℚ) / t) ^ t * p ^ t)
      ≤ (1 - p) ^ (U.card - t) * ((U.card.choose t : ℚ) * p ^ t) :=
        mul_le_mul h1p (mul_le_mul_of_nonneg_right hch (pow_nonneg hp0 t)) hA
          (le_trans (by norm_num) h1p)
    _ = (U.card.choose t : ℚ) * p ^ t * (1 - p) ^ (U.card - t) := by ring

/-- Block-variable embedding `(j, i) ↦ finProdFinEquiv (j, i)` of block `j : Fin k`, position
`i : Fin w` into `Fin (k * w)`. -/
def blockVar (k w : Nat) (j : Fin k) (i : Fin w) : Fin (k * w) := finProdFinEquiv (j, i)

/-- Odd-Hamming-weight assignments of `w` bits, as a duplicate-free list. -/
noncomputable def oddAssignments (w : Nat) : List (Fin w → Bool) :=
  (Finset.univ.filter (fun a : Fin w → Bool => boolHammingWeight a % 2 = 1)).toList

/-- Minterm `AND` term of width `w` recognizing assignment `a` on block `j`. -/
def blockMinterm (k w : Nat) (j : Fin k) (a : Fin w → Bool) : Term (k * w) :=
  (List.finRange w).map (fun i => (⟨blockVar k w j i, !(a i)⟩ : Lit (k * w)))

/-- Bottom `AND` terms of the `PARITY_{kw}` witness: the odd minterms of each of the `k` blocks. -/
noncomputable def parityBlockBottoms (k w : Nat) : List (BottomGate (k * w)) :=
  (List.finRange k).flatMap
    (fun j => (oddAssignments w).map (fun a => BottomGate.andTerm (blockMinterm k w j a)))

/-- **`Thm 52` / `Thm 54` witness (`G(k) ◦ AND_w`):** the repaired parity-cutoff gate
`parityCutoffG k` (`[KUM23-E3]`) over the odd minterms of `k` blocks of width `w`. At most one
minterm per block fires, so at most `k` bottom terms are satisfied and the gate computes their
parity, which is `PARITY_{kw}`. -/
noncomputable def parityBlockNode (k w : Nat) : HybridBaseNode (k * w) k where
  bottoms := parityBlockBottoms k w
  gate := parityCutoffG k (parityBlockBottoms k w).length
  polarity_match := by
    rw [List.all_eq_true]
    intro b hb
    simp only [parityBlockBottoms, List.mem_flatMap, List.mem_map] at hb
    obtain ⟨j, _, a, _, rfl⟩ := hb
    rfl

private theorem blockMinterm_eval (k w : Nat) (j : Fin k) (a : Fin w → Bool)
    (x : Fin (k * w) → Bool) :
    Term.eval (blockMinterm k w j a) x = decide (a = fun i => x (blockVar k w j i)) := by
  unfold Term.eval blockMinterm
  rw [List.all_map]
  apply Bool.eq_iff_iff.mpr
  rw [List.all_eq_true, decide_eq_true_iff]
  constructor
  · intro h
    funext i
    have hi := h i (List.mem_finRange i)
    simp only [Function.comp_apply, Lit.eval] at hi
    cases ha : a i <;> cases hx : x (blockVar k w j i) <;> simp_all
  · intro h i _
    subst h
    simp only [Function.comp_apply, Lit.eval]
    cases x (blockVar k w j i) <;> rfl

private theorem count_true_map_decide_eq {α : Type} [DecidableEq α] (v : α) :
    ∀ l : List α, (l.map (fun a => decide (a = v))).count true = l.count v
  | [] => rfl
  | a :: l => by
      rw [List.map_cons, List.count_cons, List.count_cons, count_true_map_decide_eq v l]
      by_cases h : a = v <;> simp [h]

private theorem parityBlockNode_hw (k w : Nat) (x : Fin (k * w) → Bool)
    (bs : List (BottomGate (k * w))) (hbs : bs = parityBlockBottoms k w) :
    boolHammingWeight (fun j : Fin bs.length => bs[j.val].eval x) =
      ∑ j : Fin k, (if boolHammingWeight (fun i => x (blockVar k w j i)) % 2 = 1 then 1 else 0) := by
  rw [boolHammingWeight_eq_list_count]
  rw [show List.ofFn (fun j : Fin bs.length => bs[j.val].eval x) = bs.map (BottomGate.eval x)
      from List.ofFn_getElem_eq_map _ _]
  subst hbs
  rw [parityBlockBottoms, List.map_flatMap, List.count_flatMap, Fin.sum_univ_def]
  congr 1
  apply List.map_congr_left
  intro j _
  have hmap : (oddAssignments w).map
      (fun a => BottomGate.eval x (BottomGate.andTerm (blockMinterm k w j a))) =
      (oddAssignments w).map (fun a => decide (a = fun i => x (blockVar k w j i))) :=
    List.map_congr_left (fun a _ => blockMinterm_eval k w j a x)
  simp only [Function.comp_apply, List.map_map, Function.comp_def]
  rw [hmap, count_true_map_decide_eq]
  have hnd : (oddAssignments w).Nodup := Finset.nodup_toList _
  have hmem : ∀ v : Fin w → Bool, v ∈ oddAssignments w ↔ boolHammingWeight v % 2 = 1 := by
    intro v
    simp [oddAssignments]
  by_cases hodd : boolHammingWeight (fun i => x (blockVar k w j i)) % 2 = 1
  · rw [List.count_eq_one_of_mem hnd ((hmem _).mpr hodd)]
    simp [hodd]
  · rw [List.count_eq_zero_of_not_mem (fun h => hodd ((hmem _).mp h))]
    simp [hodd]

private theorem decide_succ_mod_two (L : Nat) :
    decide ((L + 1) % 2 = 1) = !decide (L % 2 = 1) := by
  rcases Nat.mod_two_eq_zero_or_one L with h | h
  · have h' : (L + 1) % 2 = 1 := by omega
    simp [h, h']
  · have h' : (L + 1) % 2 = 0 := by omega
    simp [h, h']

private theorem foldl_parity_count {n : Nat} (U : Finset (Fin n)) (x : Fin n → Bool) :
    ∀ (l : List (Fin n)) (b : Bool),
      l.foldl (fun acc i => if i ∈ U then xor acc (x i) else acc) b =
        xor b (decide ((l.filter (fun i => decide (i ∈ U) && x i)).length % 2 = 1))
  | [], b => by simp
  | a :: l, b => by
      rw [List.foldl_cons, foldl_parity_count U x l, List.filter_cons]
      by_cases haU : a ∈ U
      · cases hxa : x a
        · simp [haU]
        · simp only [haU, decide_true, Bool.and_self, ↓reduceIte, List.length_cons,
            decide_succ_mod_two]
          cases b <;> cases decide ((l.filter (fun i => decide (i ∈ U) && x i)).length % 2 = 1) <;>
            rfl
      · simp [haU]

private theorem filter_length_eq_count {n : Nat} (x : Fin n → Bool) : ∀ l : List (Fin n),
    (l.filter (fun i => decide (i ∈ (Finset.univ : Finset (Fin n))) && x i)).length =
      (l.map x).count true
  | [] => rfl
  | a :: l => by
      rw [List.filter_cons, List.map_cons, List.count_cons, ← filter_length_eq_count x l]
      cases x a <;> simp

/-- `PARITY_n x` equals the parity of the Hamming weight of `x`. -/
theorem parityFn_eq_decide_hw {n : Nat} (x : Fin n → Bool) :
    parityFn x = decide (boolHammingWeight x % 2 = 1) := by
  unfold parityFn parityOn
  rw [foldl_parity_count, Bool.false_xor, filter_length_eq_count, boolHammingWeight_eq_list_count,
    List.ofFn_eq_map]

private theorem hw_eq_sum_blocks (k w : Nat) (x : Fin (k * w) → Bool) :
    boolHammingWeight x = ∑ j : Fin k, boolHammingWeight (fun i => x (blockVar k w j i)) := by
  unfold boolHammingWeight
  simp only [Finset.card_filter]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  rfl

private theorem sum_mod_two_eq_count_odd {k : Nat} (c : Fin k → Nat) :
    (∑ j, c j) % 2 = (∑ j, (if c j % 2 = 1 then 1 else 0)) % 2 := by
  rw [Finset.sum_nat_mod]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rcases Nat.mod_two_eq_zero_or_one (c j) with h | h <;> simp [h]

/-- `parityBlockNode k w` computes `PARITY_{kw}` exactly. -/
theorem parityBlockNode_eval (k w : Nat) (x : Fin (k * w) → Bool) :
    (parityBlockNode k w).eval x = parityFn x := by
  have hhw := parityBlockNode_hw k w x _ rfl
  have hle : (∑ j : Fin k,
      (if boolHammingWeight (fun i => x (blockVar k w j i)) % 2 = 1 then 1 else 0)) ≤ k := by
    calc _ ≤ ∑ _j : Fin k, 1 := Finset.sum_le_sum (fun j _ => by split_ifs <;> omega)
      _ = k := by simp
  unfold HybridBaseNode.eval parityBlockNode
  dsimp only
  rw [parityCutoffG_eq_parity_of_le k _ _ (by rw [hhw]; exact hle), hhw, parityFn_eq_decide_hw,
    hw_eq_sum_blocks k w x]
  exact (congrArg (fun s => decide (s = 1))
    (sum_mod_two_eq_count_odd (fun j => boolHammingWeight (fun i => x (blockVar k w j i))))).symm

/-- `parityBlockNode k w` has bottom width exactly `w`. -/
theorem parityBlockNode_hasWidth (k w : Nat) : (parityBlockNode k w).HasWidth w := by
  intro b hb
  simp only [parityBlockNode, parityBlockBottoms, List.mem_flatMap, List.mem_map] at hb
  obtain ⟨j, _, a, _, rfl⟩ := hb
  simp [BottomGate.width, blockMinterm]

/-- `parityBlockNode k w` has at most `k · 2^w` bottom `AND` terms. -/
theorem parityBlockNode_bottoms_length (k w : Nat) :
    (parityBlockNode k w).bottoms.length ≤ k * 2 ^ w := by
  show (parityBlockBottoms k w).length ≤ k * 2 ^ w
  have hodd : (oddAssignments w).length ≤ 2 ^ w := by
    unfold oddAssignments
    rw [Finset.length_toList]
    calc _ ≤ (Finset.univ : Finset (Fin w → Bool)).card := Finset.card_filter_le _ _
      _ = 2 ^ w := by simp
  rw [parityBlockBottoms, List.length_flatMap]
  simp only [List.length_map]
  rw [List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]
  exact Nat.mul_le_mul_left k hodd

/-- **`Kumar '23` Theorem 52 (Switching-Lemma Tightness, repaired `[KUM23-E4]`):** the explicit
`G(k) ◦ AND_w` node `parityBlockNode k w` computes `PARITY_{kw}` with bottom width `w`, and for
every `0 ≤ p ≤ 1` with `2kwp ≤ 1` and every `1 ≤ t ≤ kw`,
`Pr_{ρ ~ R_p}[DT(C|ρ) ≥ t] ≥ (1/2) (kwp/t)^t` (sharp universal form). -/
theorem kumar23_thm52_switching_tightness (k w : Nat) :
    (parityBlockNode k w).HasWidth w ∧ (∀ x, (parityBlockNode k w).eval x = parityFn x) ∧
    ∀ (p : ℚ) (t : Nat), 0 ≤ p → p ≤ 1 → 2 * ((k * w : Nat) : ℚ) * p ≤ 1 → 1 ≤ t →
      t ≤ k * w →
      (1 / 2 : ℚ) * (((k * w : Nat) : ℚ) * p / t) ^ t ≤
        @restrProb (k * w) p (fun ρ => ¬ HasDTDepth (parityBlockNode k w).eval ρ (t - 1))
          (fun _ => Classical.propDecidable _) := by
  refine ⟨parityBlockNode_hasWidth k w, parityBlockNode_eval k w,
    fun p t hp0 hp1 hsmall ht1 htn => ?_⟩
  have hU : (Finset.univ : Finset (Fin (k * w))).card = k * w := by simp
  have hlow := restrProb_liveOn_ge_lower hp0 hp1 (Finset.univ : Finset (Fin (k * w))) ht1
    (by rw [hU]; exact htn) (by rw [hU]; exact hsmall)
  rw [hU] at hlow
  refine le_trans hlow ?_
  have hev : (parityBlockNode k w).eval = parityFn := funext (parityBlockNode_eval k w)
  refine @restrProb_mono (k * w) p hp0 hp1 (fun ρ => t ≤ liveOn Finset.univ ρ)
    (fun ρ => ¬ HasDTDepth (parityBlockNode k w).eval ρ (t - 1)) _
    (fun _ => Classical.propDecidable _) (fun ρ hlive hdt => ?_)
  rw [hev] at hdt
  have hst := stars_le_of_hasDTDepth_parity hdt
  have hlive' : t ≤ stars ρ := hlive
  omega

/-- **Scoped `Thm 52` (`[KUM23-E4]`, `k/2 ≤ t ≤ k`):** for `1 ≤ w`, `0 ≤ p ≤ 1`, `2kwp ≤ 1`, and
`1 ≤ t` with `k ≤ 2t` and `t ≤ k`, `Pr_{ρ ~ R_p}[DT(C|ρ) ≥ t] ≥ (1/2) 2^{⌊k/2⌋} (pw/2)^t`. -/
theorem kumar23_thm52_scoped {k w t : Nat} {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hsmall : 2 * ((k * w : Nat) : ℚ) * p ≤ 1) (ht1 : 1 ≤ t) (hkt : k ≤ 2 * t) (htk : t ≤ k)
    (hw : 1 ≤ w) :
    (1 / 2 : ℚ) * (2 : ℚ) ^ (k / 2) * ((1 / 2 : ℚ) * p * w) ^ t ≤
      @restrProb (k * w) p (fun ρ => ¬ HasDTDepth (parityBlockNode k w).eval ρ (t - 1))
        (fun _ => Classical.propDecidable _) := by
  have hmain := (kumar23_thm52_switching_tightness k w).2.2 p t hp0 hp1 hsmall ht1
    (le_trans htk (Nat.le_mul_of_pos_right k hw))
  refine le_trans ?_ hmain
  have htpos : (0 : ℚ) < (t : ℚ) := by exact_mod_cast ht1
  have hwp : (0 : ℚ) ≤ p * w := by positivity
  have hbase : p * w ≤ ((k * w : Nat) : ℚ) * p / t := by
    rw [le_div_iff₀ htpos]
    push_cast
    have htk' : (t : ℚ) ≤ k := by exact_mod_cast htk
    nlinarith [mul_nonneg hp0 (Nat.cast_nonneg w : (0 : ℚ) ≤ w)]
  have h1 : (p * w) ^ t ≤ (((k * w : Nat) : ℚ) * p / t) ^ t := pow_le_pow_left₀ hwp hbase t
  have h2 : (2 : ℚ) ^ (k / 2) * ((1 / 2 : ℚ) * p * w) ^ t ≤ (p * w) ^ t := by
    have hsplit : (p * w) ^ t = (2 : ℚ) ^ t * ((1 / 2 : ℚ) * p * w) ^ t := by
      rw [← mul_pow]
      congr 1
      ring
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
  nlinarith

/-- Decision tree computing `b ⊕ PARITY(vs)` by querying the variables of `vs` in order. -/
def parityListDT {n : Nat} : List (Fin n) → Bool → DT n Bool
  | [], b => .leaf b
  | v :: vs, b => .branch v (parityListDT vs b) (parityListDT vs (!b))

private theorem parityListDT_depth {n : Nat} :
    ∀ (vs : List (Fin n)) (b : Bool), (parityListDT vs b).depth ≤ vs.length
  | [], _ => le_refl 0
  | v :: vs, b => by
      have h0 := parityListDT_depth vs b
      have h1 := parityListDT_depth vs (!b)
      simp only [parityListDT, DT.depth, List.length_cons]
      omega

private theorem parityListDT_eval {n : Nat} (x : Fin n → Bool) :
    ∀ (vs : List (Fin n)) (b : Bool),
      (parityListDT vs b).eval x = xor b (decide ((vs.filter (fun i => x i)).length % 2 = 1))
  | [], b => by simp [parityListDT, DT.eval]
  | v :: vs, b => by
      simp only [parityListDT, DT.eval, List.filter_cons]
      cases hxv : x v
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact parityListDT_eval x vs b
      · simp only [↓reduceIte, List.length_cons]
        rw [parityListDT_eval x vs (!b), decide_succ_mod_two]
        cases b <;> cases decide ((vs.filter (fun i => x i)).length % 2 = 1) <;> rfl

private theorem length_filter_finRange {n : Nat} (q : Fin n → Prop) [DecidablePred q] :
    ((List.finRange n).filter (fun j => decide (q j))).length = (Finset.univ.filter q).card := by
  have hu : Finset.univ.filter q = ((List.finRange n).filter (fun j => decide (q j))).toFinset := by
    ext j
    simp
  rw [hu, List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]

/-- Every restriction admits a decision tree for `PARITY_n|_ρ` of depth `stars ρ`. -/
theorem hasDTDepth_parity_stars {n : Nat} (ρ : Restr n) : HasDTDepth parityFn ρ (stars ρ) := by
  obtain ⟨c, hc⟩ := parityOn_applyRestr (Finset.univ : Finset (Fin n)) ρ
  let vs := (List.finRange n).filter (fun i => decide (ρ i = none))
  refine ⟨parityListDT vs c, ?_, fun x => ?_⟩
  · have hlen : vs.length = stars ρ := by
      dsimp only [vs]
      rw [length_filter_finRange]
      rfl
    exact hlen ▸ parityListDT_depth vs c
  · rw [parityListDT_eval]
    unfold parityFn
    rw [hc x]
    congr 1
    unfold parityOn
    rw [foldl_parity_count, Bool.false_xor]
    have hfl : (vs.filter (fun i => x i)) =
        (List.finRange n).filter (fun i => decide (i ∈ liveVars ρ) && x i) := by
      dsimp only [vs]
      rw [List.filter_filter]
      apply List.filter_congr
      intro i _
      simp [liveVars, Bool.and_comm]
    rw [hfl]
    rfl

/-- **`[KUM23-E4]` refutation of the printed `Thm 52` bound:** at `k = 4`, `w = 2`, `p = 1/20`,
`t = 8`, the true probability that `parityBlockNode 4 2` (`= PARITY_8`) needs depth `≥ 8` is at
most `(1/20)^8`, strictly below Kumar's printed lower bound `2^{k/2} (pw/2)^t = 4 · (1/20)^8`. -/
theorem kumar23_thm52_printed_bound_refuted :
    @restrProb (4 * 2) (1 / 20) (fun ρ => ¬ HasDTDepth (parityBlockNode 4 2).eval ρ (8 - 1))
        (fun _ => Classical.propDecidable _) <
      (2 : ℚ) ^ (4 / 2) * ((1 / 2 : ℚ) * (1 / 20) * 2) ^ 8 := by
  have hev : (parityBlockNode 4 2).eval = parityFn := funext (parityBlockNode_eval 4 2)
  have hp0 : (0 : ℚ) ≤ 1 / 20 := by norm_num
  have hp1 : (1 / 20 : ℚ) ≤ 1 := by norm_num
  have hmono := @restrProb_mono (4 * 2) (1 / 20) hp0 hp1
    (fun ρ => ¬ HasDTDepth (parityBlockNode 4 2).eval ρ (8 - 1))
    (fun ρ => (Finset.univ : Finset (Fin (4 * 2))).filter (fun i => ρ i = none) = Finset.univ)
    (fun _ => Classical.propDecidable _) _ (fun ρ hbad => by
      rw [hev] at hbad
      have hst : 8 ≤ stars ρ := by
        by_contra hlt
        exact hbad (by
          obtain ⟨T, hT, hTe⟩ := hasDTDepth_parity_stars ρ
          exact ⟨T, by omega, hTe⟩)
      apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
      have : stars ρ = (Finset.univ.filter (fun i => ρ i = none)).card := rfl
      simp only [Finset.card_univ, Fintype.card_fin]
      omega)
  have hval := restrProb_liveSet_eq (n := 4 * 2) (1 / 20) Finset.univ Finset.univ (le_refl _)
  rw [hval] at hmono
  refine lt_of_le_of_lt hmono ?_
  simp only [Finset.card_univ, Fintype.card_fin, Nat.sub_self, pow_zero, mul_one]
  norm_num

/-! ## Section 3: `Thm 54` at Depth `2` -/

/-- Depth-2 `GC⁰(k) ◦ AND_w` circuit (`HybridGC0` with a single base node) computing
`PARITY_{kw}`. -/
noncomputable def parityDepth2Circuit (k w : Nat) : HybridGC0 (k * w) k where
  baseLayer := [parityBlockNode k w]
  upperLayers := []
  output := .prev 0

/-- **`Kumar '23` Theorem 54 at depth `2` (`[KUM23-E6]`, `1 ≤ k`):** `parityDepth2Circuit k w` is a
well-formed `GC⁰_1(k) ◦ AND_w` circuit (Kumar depth `2`) with bottom width `w`, effective size `1`,
at most `k · 2^w` bottom terms, and computing `PARITY_{kw}` exactly, i.e. size
`k · 2^{O(n/k)} = k · 2^{O((n/k)^{1/(d-1)})}` at `d = 2` (plus `n = kw` input wires). -/
theorem kumar23_thm54_depth2_parity (k w : Nat) :
    (parityDepth2Circuit k w).WellFormed ∧ (parityDepth2Circuit k w).depth = 1 ∧
    (parityDepth2Circuit k w).effectiveSize = 1 ∧ (parityDepth2Circuit k w).HasWidth w ∧
    (parityBlockNode k w).bottoms.length ≤ k * 2 ^ w ∧
    ∀ x, (parityDepth2Circuit k w).eval x = parityFn x := by
  refine ⟨⟨trivial, by simp [parityDepth2Circuit]⟩, rfl, rfl, ?_,
    parityBlockNode_bottoms_length k w, fun x => ?_⟩
  · intro h hh
    simp only [parityDepth2Circuit, List.mem_singleton] at hh
    subst hh
    exact parityBlockNode_hasWidth k w
  · simp [parityDepth2Circuit, HybridGC0.eval, LayeredGC0.evalLayers, LayerWire.eval,
      parityBlockNode_eval]

end PNP.Kumar23ParityCorrelationAndTightnessTheorem
