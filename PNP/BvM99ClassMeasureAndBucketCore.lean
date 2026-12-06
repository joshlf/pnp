/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BvM99MeasureAndQueryHardnessCore

/-!
# Buhrman–van Melkebeek (1999) Class-Measure, Conservation, and Bucket-Diagonalization Core

This module builds the measure-theoretic and combinatorial engine for Harry Buhrman and Dieter van
Melkebeek, *"Hard Sets Are Hard to Find"*, *Journal of Computer and System Sciences*
**59**(2):327–345, 1999 (`doi:10.1006/jcss.1999.1650`), on top of the clocked `WordProg` /
`OracleProg` and pure-`ℚ` Lutz measure core of `PNP.BvM99MeasureAndQueryHardnessCore`.

## Main Results

1. **`p₂`-Measure Union Closure (`Section 1`):**
   - `hasP2MeasureZero_union` and `bvm99_p2_union_measure_zero` (exact countable `p₂`-uniform
     union closure for `P2UniformMartingaleFamily`).
2. **Exact Subset-Query Martingale & Short-Query Bucket Engine (`Section 2`):**
   - `querySubsetMartingale` and `isMartingale_querySubsetMartingale`: exact rational martingale
     betting solely on a finite nodup query set `qs` and doubling capital on any minority event.
   - `qBound`, `shortLen`, `shortLen_poly_inv_bound`, `bvm99_short_query_bucket_pigeonhole`, and
     `bvm99_majority_diagonalization_lemma`: for any `0 ≤ α < 1` and `≤_{n^α-tt}^p` reduction,
     pigeonhole produces `q + 1` length-`n` inputs sharing the exact same short-query list
     (`|y| ≤ shortLen α C n = Ω(n^{1-α})`), forcing a `(q + 1)`-bit target vector outside every
     conditional majority vector.
3. **Fuel Determinism, Lutz Measure Conservation, and `P`/`NP`/`E`/`EXP` Bounds (`Section 3`):**
   - `evalProgAux_fuel_mono`, `evalProgAux_unique`, `not_hasPMeasureZero_inE`,
     `not_hasP2MeasureZero_inEXP`, `hasPMeasureZero_inP`, `hasP2MeasureZero_inP`, and
     `inNP_subset_inEXP`.
-/

set_option autoImplicit false

namespace PNP.BvM99ClassMeasureAndBucketCore

open scoped BigOperators
open PNP.BvM99MeasureAndQueryHardnessCore

/-! ## Section 1: `p₂`-Measure Union Closure, Conservation, and `P`/`NP`/`E`/`EXP` Measure -/

/-- Exact arithmetic helper: `c₁ * M^k₁ + c₂ * M^k₂ ≤ (c₁ + c₂) * M^(max k₁ k₂)`. -/
theorem nat_mul_pow_add_le {M c₁ k₁ c₂ k₂ : ℕ} (hM : 1 ≤ M) :
    c₁ * M ^ k₁ + c₂ * M ^ k₂ ≤ (c₁ + c₂) * M ^ (max k₁ k₂) := by
  have h1 : M ^ k₁ ≤ M ^ max k₁ k₂ := Nat.pow_le_pow_right hM (le_max_left _ _)
  have h2 : M ^ k₂ ≤ M ^ max k₁ k₂ := Nat.pow_le_pow_right hM (le_max_right _ _)
  have hm1 : c₁ * M ^ k₁ ≤ c₁ * M ^ max k₁ k₂ := Nat.mul_le_mul_left c₁ h1
  have hm2 : c₂ * M ^ k₂ ≤ c₂ * M ^ max k₁ k₂ := Nat.mul_le_mul_left c₂ h2
  rw [Nat.add_mul]; omega

/-- Exact arithmetic helper: `2 ^ a + 2 ^ b ≤ 2 ^ (max a b + 1)`. -/
theorem two_pow_add_le (a b : ℕ) : 2 ^ a + 2 ^ b ≤ 2 ^ (max a b + 1) := by
  have h1 : 2 ^ a ≤ 2 ^ max a b := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have h2 : 2 ^ b ≤ 2 ^ max a b := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  rw [pow_succ]; omega

/-- Elementary bound: `a ≤ 2 ^ a` for all `a : ℕ`. -/
theorem nat_le_two_pow (a : ℕ) : a ≤ 2 ^ a :=
  Nat.le_of_lt Nat.lt_two_pow_self

/-- `p₂` exponent fuel program computing `2 ^ (c * (Nat.log 2 (n + 2) + 1) ^ k)`. -/
def p2FuelProg (c k : ℕ) (nExpr : WordProg) : WordProg :=
  .unop .natPow2
    (polyFuelProg c k (.unop .natLog2 (.binop .natAdd nExpr (.constNat 2))))

/-- `p2FuelProg` is oracle-free whenever `nExpr` is oracle-free. -/
theorem p2FuelProg_isOracleFree (c k : ℕ) {nExpr : WordProg} (h : nExpr.IsOracleFree) :
    (p2FuelProg c k nExpr).IsOracleFree :=
  polyFuelProg_isOracleFree c k ⟨h, trivial⟩

/-- Fuel cost bound for `p2FuelProg c k nExpr`. -/
theorem runsIn_p2FuelProg {H : Oracle} {env : List Val} {nExpr : WordProg} {n cn : ℕ}
    (hn : RunsIn H nExpr env (.nat n) cn) (c k : ℕ) :
    let L := Nat.log 2 (n + 2) + 1
    let exp := c * L ^ k
    RunsIn H (p2FuelProg c k nExpr) env (.nat (2 ^ exp))
      (valSize (.nat c) + 1 +
        (k * ((cn + 3 + valSize (.nat (n + 2)) + 1 + valSize (.nat (Nat.log 2 (n + 2))) + 1) +
          valSize (.nat L) + 1 + k * (Nat.log 2 L + 2) + 4) + 3) +
        valSize (.nat exp) + 1 + (exp + 2) + 1) := by
  intro L exp
  have h2 := runsIn_constNat H env 2
  have hadd := runsIn_binop (op := .natAdd) hn h2
  simp only [evalBinOp] at hadd
  have hlog := runsIn_unop (op := .natLog2) hadd
  simp only [evalUnaryOp] at hlog
  have hpf := runsIn_polyFuelProg hlog c k
  have hpow := runsIn_unop (op := .natPow2) hpf
  simp only [evalUnaryOp] at hpow
  refine runsIn_mono ?_ hpow
  have hlog2 : Nat.log 2 2 = 1 := by decide
  have hv2 : valSize (.nat 2) = 2 := by simp [valSize, hlog2]
  have hvp : valSize (.nat (2 ^ exp)) = exp + 1 := by
    simp [valSize, Nat.log_pow (by omega : 1 < 2)]
  dsimp only [L, exp] at *
  rw [hv2, hvp]
  have h21 : (2 : ℕ) + 1 = 3 := rfl
  rw [h21]
  omega

/-- Simplified cost bound for `p2FuelProg c k nExpr` parameterized by a dominating scale `M`. -/
theorem p2FuelProg_cost_le {H : Oracle} {env : List Val} {nExpr : WordProg} {m cn M : ℕ}
    (hn : RunsIn H nExpr env (.nat m) cn) (c k : ℕ)
    (hM : 1 ≤ M) (hcn : cn ≤ 8 * M) (hm : m + 2 ≤ M)
    (hexp : c * (Nat.log 2 (m + 2) + 1) ^ k ≤ M) :
    RunsIn H (p2FuelProg c k nExpr) env (.nat (2 ^ (c * (Nat.log 2 (m + 2) + 1) ^ k)))
      ((valSize (.nat c) + k * (24 + 4 * k) + 16) * M) := by
  refine runsIn_mono ?_ (runsIn_p2FuelProg hn c k)
  set Lm := Nat.log 2 (m + 2) + 1
  set ex := c * Lm ^ k
  have hLm : Lm ≤ 2 * M := by have := log2_le_self (m + 2); omega
  have hv1 : valSize (.nat (m + 2)) ≤ 2 * M := by simp [valSize]; omega
  have hv2 : valSize (.nat (Nat.log 2 (m + 2))) ≤ 2 * M := by
    have := log2_le_self (Nat.log 2 (m + 2)); simp [valSize]; omega
  have hv3 : valSize (.nat Lm) ≤ 3 * M := by have := log2_le_self Lm; simp [valSize]; omega
  have hlogL : Nat.log 2 Lm ≤ 2 * M := le_trans (log2_le_self Lm) hLm
  have hvex : valSize (.nat ex) ≤ M + 1 := by have := log2_le_self ex; simp [valSize]; omega
  have hvc : valSize (.nat c) ≤ valSize (.nat c) * M := Nat.le_mul_of_pos_right _ hM
  have hbody : (cn + 3 + valSize (.nat (m + 2)) + 1 + valSize (.nat (Nat.log 2 (m + 2))) + 1) +
      valSize (.nat Lm) + 1 + k * (Nat.log 2 Lm + 2) + 4 ≤ (24 + 4 * k) * M := by
    have hkm : k * (Nat.log 2 Lm + 2) ≤ 4 * k * M := by
      calc k * (Nat.log 2 Lm + 2) ≤ k * (4 * M) := Nat.mul_le_mul_left k (by omega)
        _ = 4 * k * M := by ring
    have hexp2 : (24 + 4 * k) * M = 24 * M + 4 * k * M := by ring
    omega
  have hkmul : k * ((cn + 3 + valSize (.nat (m + 2)) + 1 +
      valSize (.nat (Nat.log 2 (m + 2))) + 1) + valSize (.nat Lm) + 1 +
      k * (Nat.log 2 Lm + 2) + 4) ≤ k * (24 + 4 * k) * M := by
    calc k * _ ≤ k * ((24 + 4 * k) * M) := Nat.mul_le_mul_left k hbody
      _ = k * (24 + 4 * k) * M := by ring
  have htot : (valSize (.nat c) + k * (24 + 4 * k) + 16) * M =
      valSize (.nat c) * M + k * (24 + 4 * k) * M + 16 * M := by ring
  dsimp only [Lm, ex] at *
  omega

/-- Helper: `c * (Nat.log 2 (n + 2) + 1) ^ k` dominates polynomial-in-`log` overhead. -/
theorem p2_poly_overhead_le (C0 c k : ℕ) (n : ℕ) :
    let L := Nat.log 2 (n + 2) + 1
    C0 * L ^ (k + 2) ≤ 2 ^ ((C0 + c + k + 4) * L ^ (k + 1)) := by
  intro L
  have h1 : 1 ≤ L := by dsimp only [L]; omega
  have hC : C0 ≤ 2 ^ C0 := nat_le_two_pow C0
  have hL : L ^ (k + 2) ≤ (2 ^ L) ^ (k + 2) := Nat.pow_le_pow_left (nat_le_two_pow L) _
  rw [← pow_mul] at hL
  have hmul : C0 * L ^ (k + 2) ≤ 2 ^ (C0 + L * (k + 2)) := by
    rw [pow_add 2]; exact Nat.mul_le_mul hC hL
  refine le_trans hmul (Nat.pow_le_pow_right (by omega) ?_)
  have hLk : L ≤ L ^ (k + 1) := by
    calc L = L ^ 1 := (pow_one _).symm
      _ ≤ L ^ (k + 1) := Nat.pow_le_pow_right h1 (by omega)
  have h1L : 1 ≤ L ^ (k + 1) := Nat.one_le_pow _ _ h1
  nlinarith

/-- Finite union closure of `HasP2MeasureZero`. -/
theorem hasP2MeasureZero_union {X Y : Set Lang}
    (hX : HasP2MeasureZero X) (hY : HasP2MeasureZero Y) : HasP2MeasureZero (X ∪ Y) := by
  rcases hX with ⟨M₁, hM₁⟩
  rcases hY with ⟨M₂, hM₂⟩
  let f1 := p2FuelProg M₁.c M₁.k (.unop .wordLen (.var 0))
  let f2 := p2FuelProg M₂.c M₂.k (.unop .wordLen (.var 0))
  let p : WordProg := .binop .ratAdd (callPureProg M₁.prog f1 (.var 0))
    (callPureProg M₂.prog f2 (.var 0))
  have hof : p.IsOracleFree :=
    ⟨callPureProg_isOracleFree _ (p2FuelProg_isOracleFree _ _ trivial) trivial,
     callPureProg_isOracleFree _ (p2FuelProg_isOracleFree _ _ trivial) trivial⟩
  let K := max M₁.k M₂.k + 2
  let C0 := valSize (.nat (encodeWordProg M₁.prog)) + valSize (.nat (encodeWordProg M₂.prog)) +
    valSize (.nat M₁.c) + valSize (.nat M₂.c) +
    M₁.k * (16 + 4 * M₁.k) + M₂.k * (16 + 4 * M₂.k) + 8 * (M₁.c + M₂.c) + 128
  let C := C0 + M₁.c + M₂.c + K + 8
  refine ⟨⟨fun w => M₁.d w + M₂.d w, isMartingale_add M₁.isMart M₂.isMart, p, hof, C, K, fun w => ?_⟩,
    fun L hL => ?_⟩
  · set n := w.length
    set L := Nat.log 2 (n + 2) + 1
    set LK := L ^ K
    have hL1 : 1 ≤ L := by omega
    have hLK1 : 1 ≤ LK := Nat.one_le_pow _ _ hL1
    have hvar := runsIn_var0 (fun _ => false) (.word w) []
    have hlen := runsIn_unop (op := .wordLen) hvar
    simp only [evalUnaryOp] at hlen
    have hc1 := runsIn_callPureProg (runsIn_p2FuelProg hlen M₁.c M₁.k) hvar (M₁.computes w)
    have hc2 := runsIn_callPureProg (runsIn_p2FuelProg hlen M₂.c M₂.k) hvar (M₂.computes w)
    have hadd := runsIn_binop (op := .ratAdd) hc1 hc2
    simp only [evalBinOp] at hadd
    refine runsIn_mono ?_ hadd
    set E₁ := M₁.c * L ^ M₁.k
    set E₂ := M₂.c * L ^ M₂.k
    set Emax := (M₁.c + M₂.c + 2) * L ^ (max M₁.k M₂.k + 1)
    have hE1 : E₁ ≤ Emax := by
      have h1 : L ^ M₁.k ≤ L ^ (max M₁.k M₂.k + 1) := Nat.pow_le_pow_right hL1 (by omega)
      have h2 := Nat.mul_le_mul_left M₁.c h1
      have h3 : M₁.c * L ^ (max M₁.k M₂.k + 1) ≤ Emax :=
        Nat.mul_le_mul_right _ (by omega)
      exact le_trans h2 h3
    have hE2 : E₂ ≤ Emax := by
      have h1 : L ^ M₂.k ≤ L ^ (max M₁.k M₂.k + 1) := Nat.pow_le_pow_right hL1 (by omega)
      have h2 := Nat.mul_le_mul_left M₂.c h1
      have h3 : M₂.c * L ^ (max M₁.k M₂.k + 1) ≤ Emax :=
        Nat.mul_le_mul_right _ (by omega)
      exact le_trans h2 h3
    have h2n : n + 2 ≤ 2 ^ L := le_of_lt (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n + 2))
    have hLE : L ≤ Emax := by
      have h1 : L ≤ L ^ (max M₁.k M₂.k + 1) := by
        calc L = L ^ 1 := (pow_one _).symm
          _ ≤ L ^ (max M₁.k M₂.k + 1) := Nat.pow_le_pow_right hL1 (by omega)
      dsimp only [Emax]; nlinarith
    have h2L : 2 ^ L ≤ 2 ^ Emax := Nat.pow_le_pow_right (by omega) hLE
    have h2E1 : 2 ^ E₁ ≤ 2 ^ Emax := Nat.pow_le_pow_right (by omega) hE1
    have h2E2 : 2 ^ E₂ ≤ 2 ^ Emax := Nat.pow_le_pow_right (by omega) hE2
    have hvs1 : valSize (.rat (M₁.d w)) ≤ 2 ^ Emax := le_trans (M₁.computes w).valSize_le h2E1
    have hvs2 : valSize (.rat (M₂.d w)) ≤ 2 ^ Emax := le_trans (M₂.computes w).valSize_le h2E2
    have hvsp1 : valSize (.pair (.bool true) (.rat (M₁.d w))) ≤ 2 ^ Emax + 2 := by
      rw [valSize_pair, valSize_bool]; omega
    have hvsp2 : valSize (.pair (.bool true) (.rat (M₂.d w))) ≤ 2 ^ Emax + 2 := by
      rw [valSize_pair, valSize_bool]; omega
    have hvsadd := valSize_ratAdd_le (M₁.d w) (M₂.d w)
    have hvw : valSize (.word w) ≤ 2 ^ Emax := by simp [valSize]; omega
    have hvn : valSize (.nat n) ≤ 2 ^ Emax := by have := log2_le_self n; simp [valSize]; omega
    have hvn2 : valSize (.nat (n + 2)) ≤ L + 1 := by
      simp [valSize]; omega
    have hvlog : valSize (.nat (Nat.log 2 (n + 2))) ≤ L := by
      have := log2_le_self (Nat.log 2 (n + 2)); simp [valSize]; omega
    have hvL : valSize (.nat L) ≤ L + 1 := by have := log2_le_self L; simp [valSize]; omega
    have hlogL : Nat.log 2 L ≤ L := log2_le_self L
    have hvE1 : valSize (.nat E₁) ≤ Emax + 1 := by have := log2_le_self E₁; simp [valSize]; omega
    have hvE2 : valSize (.nat E₂) ≤ Emax + 1 := by have := log2_le_self E₂; simp [valSize]; omega
    have hL2E : L ≤ 2 ^ Emax := le_trans hLE (nat_le_two_pow Emax)
    have hE2E : Emax ≤ 2 ^ Emax := nat_le_two_pow Emax
    have h1_2E : 1 ≤ 2 ^ Emax := Nat.one_le_two_pow
    have hC0_le : C0 ≤ 2 ^ C0 := nat_le_two_pow C0
    have hinner1 : M₁.k * ((valSize (.word w) + 1 + valSize (.nat n) + 1 + 3 +
        valSize (.nat (n + 2)) + 1 + valSize (.nat (Nat.log 2 (n + 2))) + 1) +
        valSize (.nat L) + 1 + M₁.k * (Nat.log 2 L + 2) + 4) ≤
        M₁.k * (16 + 4 * M₁.k) * 2 ^ Emax := by
      have hm : M₁.k * (Nat.log 2 L + 2) ≤ 4 * M₁.k * 2 ^ Emax := by
        calc M₁.k * (Nat.log 2 L + 2) ≤ M₁.k * (4 * 2 ^ Emax) := Nat.mul_le_mul_left _ (by omega)
          _ = 4 * M₁.k * 2 ^ Emax := by ring
      have hbody : (valSize (.word w) + 1 + valSize (.nat n) + 1 + 3 +
          valSize (.nat (n + 2)) + 1 + valSize (.nat (Nat.log 2 (n + 2))) + 1) +
          valSize (.nat L) + 1 + M₁.k * (Nat.log 2 L + 2) + 4 ≤
          (16 + 4 * M₁.k) * 2 ^ Emax := by
        have : (16 + 4 * M₁.k) * 2 ^ Emax = 16 * 2 ^ Emax + 4 * M₁.k * 2 ^ Emax := by ring
        omega
      calc M₁.k * _ ≤ M₁.k * ((16 + 4 * M₁.k) * 2 ^ Emax) := Nat.mul_le_mul_left _ hbody
        _ = M₁.k * (16 + 4 * M₁.k) * 2 ^ Emax := by ring
    have hinner2 : M₂.k * ((valSize (.word w) + 1 + valSize (.nat n) + 1 + 3 +
        valSize (.nat (n + 2)) + 1 + valSize (.nat (Nat.log 2 (n + 2))) + 1) +
        valSize (.nat L) + 1 + M₂.k * (Nat.log 2 L + 2) + 4) ≤
        M₂.k * (16 + 4 * M₂.k) * 2 ^ Emax := by
      have hm : M₂.k * (Nat.log 2 L + 2) ≤ 4 * M₂.k * 2 ^ Emax := by
        calc M₂.k * (Nat.log 2 L + 2) ≤ M₂.k * (4 * 2 ^ Emax) := Nat.mul_le_mul_left _ (by omega)
          _ = 4 * M₂.k * 2 ^ Emax := by ring
      have hbody : (valSize (.word w) + 1 + valSize (.nat n) + 1 + 3 +
          valSize (.nat (n + 2)) + 1 + valSize (.nat (Nat.log 2 (n + 2))) + 1) +
          valSize (.nat L) + 1 + M₂.k * (Nat.log 2 L + 2) + 4 ≤
          (16 + 4 * M₂.k) * 2 ^ Emax := by
        have : (16 + 4 * M₂.k) * 2 ^ Emax = 16 * 2 ^ Emax + 4 * M₂.k * 2 ^ Emax := by ring
        omega
      calc M₂.k * _ ≤ M₂.k * ((16 + 4 * M₂.k) * 2 ^ Emax) := Nat.mul_le_mul_left _ hbody
        _ = M₂.k * (16 + 4 * M₂.k) * 2 ^ Emax := by ring
    have hsum_le :
        valSize (.nat (encodeWordProg M₁.prog)) + 1 +
          (valSize (.nat M₁.c) + 1 + (M₁.k * ((valSize (.word w) + 1 + valSize (.nat n) + 1 + 3 +
            valSize (.nat (n + 2)) + 1 + valSize (.nat (Nat.log 2 (n + 2))) + 1) +
            valSize (.nat L) + 1 + M₁.k * (Nat.log 2 L + 2) + 4) + 3) +
            valSize (.nat E₁) + 1 + (E₁ + 2) + 1) +
          (valSize (.word w) + 1) + 2 ^ E₁ +
          valSize (.pair (.bool true) (.rat (M₁.d w))) + 1 + valSize (.rat (M₁.d w)) + 1 +
        (valSize (.nat (encodeWordProg M₂.prog)) + 1 +
          (valSize (.nat M₂.c) + 1 + (M₂.k * ((valSize (.word w) + 1 + valSize (.nat n) + 1 + 3 +
            valSize (.nat (n + 2)) + 1 + valSize (.nat (Nat.log 2 (n + 2))) + 1) +
            valSize (.nat L) + 1 + M₂.k * (Nat.log 2 L + 2) + 4) + 3) +
            valSize (.nat E₂) + 1 + (E₂ + 2) + 1) +
          (valSize (.word w) + 1) + 2 ^ E₂ +
          valSize (.pair (.bool true) (.rat (M₂.d w))) + 1 + valSize (.rat (M₂.d w)) + 1) +
        valSize (.rat (M₁.d w + M₂.d w)) + 1 ≤ C0 * 2 ^ Emax := by
      have hp1 : valSize (.nat (encodeWordProg M₁.prog)) ≤
          valSize (.nat (encodeWordProg M₁.prog)) * 2 ^ Emax := Nat.le_mul_of_pos_right _ h1_2E
      have hp2 : valSize (.nat (encodeWordProg M₂.prog)) ≤
          valSize (.nat (encodeWordProg M₂.prog)) * 2 ^ Emax := Nat.le_mul_of_pos_right _ h1_2E
      have hc1' : valSize (.nat M₁.c) ≤ valSize (.nat M₁.c) * 2 ^ Emax :=
        Nat.le_mul_of_pos_right _ h1_2E
      have hc2' : valSize (.nat M₂.c) ≤ valSize (.nat M₂.c) * 2 ^ Emax :=
        Nat.le_mul_of_pos_right _ h1_2E
      have hC0_exp : C0 * 2 ^ Emax =
          valSize (.nat (encodeWordProg M₁.prog)) * 2 ^ Emax +
          valSize (.nat (encodeWordProg M₂.prog)) * 2 ^ Emax +
          valSize (.nat M₁.c) * 2 ^ Emax + valSize (.nat M₂.c) * 2 ^ Emax +
          M₁.k * (16 + 4 * M₁.k) * 2 ^ Emax + M₂.k * (16 + 4 * M₂.k) * 2 ^ Emax +
          8 * (M₁.c + M₂.c) * 2 ^ Emax + 128 * 2 ^ Emax := by dsimp only [C0]; ring
      omega
    refine le_trans hsum_le ?_
    calc C0 * 2 ^ Emax ≤ 2 ^ C0 * 2 ^ Emax := Nat.mul_le_mul_right _ hC0_le
      _ = 2 ^ (C0 + Emax) := (pow_add 2 C0 Emax).symm
      _ ≤ 2 ^ (C * LK) := Nat.pow_le_pow_right (by omega) (by
          have hLK_ge : L ^ (max M₁.k M₂.k + 1) ≤ LK := Nat.pow_le_pow_right hL1 (by dsimp only [K]; omega)
          have hC0_LK : C0 ≤ C0 * LK := Nat.le_mul_of_pos_right _ hLK1
          have hEm_LK : Emax ≤ (M₁.c + M₂.c + 2) * LK := Nat.mul_le_mul_left _ hLK_ge
          have hC_exp : C * LK = C0 * LK + (M₁.c + M₂.c + 2) * LK + (K + 6) * LK := by
            dsimp only [C]; ring
          omega)
  · rcases hL with hL1 | hL2
    · intro B; obtain ⟨m, hm⟩ := hM₁ L hL1 B
      exact ⟨m, by linarith [M₂.isMart.1 (charPrefix L m)]⟩
    · intro B; obtain ⟨m, hm⟩ := hM₂ L hL2 B
      exact ⟨m, by linarith [M₁.isMart.1 (charPrefix L m)]⟩

/-- **Uniform `p₂`-Union Closure (`bvm99_p2_union_measure_zero`):**
Every `p₂`-uniform countable union of `p₂`-measure-zero classes has `p₂`-measure zero, witnessed
by the exact finite-truncation delayed martingale
`truncatedUnionMartingale (fun e => 2 ^ e) F.ds (fun m => Nat.log 2 (m + 1) + 1)`. -/
theorem bvm99_p2_union_measure_zero (F : P2UniformMartingaleFamily) :
    HasP2MeasureZero (⋃ e : ℕ, {L : Lang | Succeeds (F.ds e) L}) := by
  let starts : ℕ → ℕ := fun e => 2 ^ e
  let Kfn : ℕ → ℕ := fun m => Nat.log 2 (m + 1) + 1
  -- In `foldNat (log2 (|w| + 1) + 1) (ratHalfPow (log2 (|w| + 1) + 1)) body`,
  -- env inside `body` is `[.nat e, .rat acc, .word w]`.
  let sExpr : WordProg := .unop .natPow2 (.var 0)
  let fBase : WordProg := p2FuelProg F.c F.k sExpr
  let wTake : WordProg := .binop .wordTake sExpr (.var 2)
  let dBase : WordProg := callPureProg F.prog fBase (.binop .mkPair (.var 0) wTake)
  let delExpr : WordProg :=
    .ite (.binop .natLe (.unop .wordLen (.var 2)) sExpr)
      (.unop .ratOfNat (.constNat 1))
      (.letIn dBase
        (.ite (.unop .ratIsZero (.var 0))
          (.unop .ratOfNat (.constNat 1))
          (.binop .ratDiv
            (callPureProg F.prog (p2FuelProg F.c F.k (.unop .wordLen (.var 3)))
              (.binop .mkPair (.var 1) (.var 3)))
            (.var 0))))
  let termExpr : WordProg :=
    .binop .ratMul (.unop .ratHalfPow (.unop .natSucc (.var 0))) delExpr
  let loopBody : WordProg := .binop .ratAdd (.var 1) termExpr
  let kExpr : WordProg := .unop .natSucc (.unop .natLog2 (.binop .natAdd (.unop .wordLen (.var 0)) (.constNat 1)))
  let uProg : WordProg := .foldNat kExpr (.unop .ratHalfPow kExpr) loopBody
  have huof : uProg.IsOracleFree := by
    refine ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, ⟨trivial, ⟨trivial, ?_⟩⟩⟩
    refine ⟨⟨trivial, trivial⟩, trivial, ?_, ?_⟩
    · exact callPureProg_isOracleFree _ (p2FuelProg_isOracleFree _ _ trivial) ⟨trivial, ⟨trivial, trivial⟩⟩
    · exact ⟨trivial, trivial,
        ⟨callPureProg_isOracleFree _ (p2FuelProg_isOracleFree _ _ trivial) ⟨trivial, trivial⟩, trivial⟩⟩
  have hu_mart : IsMartingale (truncatedUnionMartingale starts F.ds Kfn) :=
    isMartingale_truncatedUnionMartingale F.isMart
      (fun m => Nat.succ_le_succ (Nat.log_mono_right (by omega)))
      (fun m e he => by
        dsimp only [starts, Kfn] at *
        have hlt : m + 1 < 2 ^ (Nat.log 2 (m + 1) + 1) :=
          Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (m + 1)
        exact le_trans (le_of_lt hlt) (Nat.pow_le_pow_right (by omega) he))
  let Cf := valSize (.nat F.c) + F.k * (24 + 4 * F.k) + 16
  let Cp := valSize (.nat (encodeWordProg F.prog)) + Cf + 32
  let Cstep := 2 * Cp + 256
  let K := F.k + 2
  let C := Cstep + 4 * F.c + K + 36
  have hu_runs : ∀ w : List Bool,
      RunsIn (fun _ => false) uProg [.word w] (.rat (truncatedUnionMartingale starts F.ds Kfn w))
        (2 ^ (C * (Nat.log 2 (w.length + 2) + 1) ^ K)) := by
    intro w
    set n := w.length
    set L := Nat.log 2 (n + 2) + 1
    set Km := Kfn n
    set E := F.c * L ^ F.k
    set E2 := (F.c + 2) * L ^ (F.k + 1)
    set M := 2 ^ E2
    have hL1 : 1 ≤ L := by omega
    have hKm_le : Km ≤ L := by
      dsimp only [Km, Kfn, L]; exact Nat.succ_le_succ (Nat.log_mono_right (by omega))
    have hE_le : E ≤ E2 := by
      have h1 : L ^ F.k ≤ L ^ (F.k + 1) := Nat.pow_le_pow_right hL1 (by omega)
      exact le_trans (Nat.mul_le_mul_left F.c h1) (Nat.mul_le_mul_right _ (by omega))
    have hL_le_E2 : L ≤ E2 := by
      have h1 : L ≤ L ^ (F.k + 1) := by
        calc L = L ^ 1 := (pow_one _).symm
          _ ≤ L ^ (F.k + 1) := Nat.pow_le_pow_right hL1 (by omega)
      dsimp only [E2]; nlinarith
    have h2n : n + 2 ≤ 2 ^ L := le_of_lt (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n + 2))
    have h2E : 2 ^ E ≤ M := Nat.pow_le_pow_right (by omega) hE_le
    have h2L : 2 ^ L ≤ M := Nat.pow_le_pow_right (by omega) hL_le_E2
    have h1M : 1 ≤ M := Nat.one_le_two_pow
    have hLM : L ≤ M := le_trans hL_le_E2 (nat_le_two_pow E2)
    have hE2M : E2 ≤ M := nat_le_two_pow E2
    have hn2M : n + 2 ≤ M := le_trans h2n h2L
    let term : ℕ → ℚ := fun e => ((1 : ℚ) / 2 ^ (e + 1)) * delayUnitMartingale (2 ^ e) (F.ds e) w
    let acc : ℕ → ℚ := fun i => (1 : ℚ) / 2 ^ Km + ∑ e ∈ Finset.range i, term e
    have hacc_step : ∀ i, acc (i + 1) = acc i + term i := by
      intro i; dsimp only [acc]; rw [Finset.sum_range_succ, add_assoc]
    have hacc_end : acc Km = truncatedUnionMartingale starts F.ds Kfn w := by
      dsimp only [acc, term, truncatedUnionMartingale, starts, Km, Kfn, n]; rw [add_comm]
    let B := 2 * M + L + 16
    have hterm_vs : ∀ e < Km, valSize (.rat (term e)) ≤ B := by
      intro e he
      have hdel_vs : valSize (.rat (delayUnitMartingale (2 ^ e) (F.ds e) w)) ≤ 2 * M + 4 := by
        unfold delayUnitMartingale
        by_cases hle : w.length ≤ 2 ^ e
        · simp [hle, valSize]
        · by_cases hz : F.ds e (w.take (2 ^ e)) = 0
          · simp [hle, hz, valSize]
          · simp only [hle, hz, ↓reduceIte]
            have hw_len : (w.take (2 ^ e)).length = 2 ^ e := by simp; omega
            have h1 := (F.computes e (w.take (2 ^ e)) (by rw [hw_len])).valSize_le
            rw [hw_len] at h1
            have hlog_le : Nat.log 2 (2 ^ e + 2) + 1 ≤ L := by
              have : 2 ^ e + 2 ≤ n + 2 := by omega
              exact Nat.succ_le_succ (Nat.log_mono_right this)
            have h1' : valSize (.rat (F.ds e (w.take (2 ^ e)))) ≤ M :=
              le_trans h1 (le_trans (Nat.pow_le_pow_right (by omega)
                (Nat.mul_le_mul_left F.c (Nat.pow_le_pow_left hlog_le F.k))) h2E)
            have h2 : valSize (.rat (F.ds e w)) ≤ M :=
              le_trans (F.computes e w (by omega)).valSize_le h2E
            have hdiv := valSize_ratDiv_le (F.ds e w) (F.ds e (w.take (2 ^ e)))
            omega
      have hhp := valSize_ratHalfPow_le (e + 1)
      have hmul := valSize_ratMul_le ((1 : ℚ) / 2 ^ (e + 1)) (delayUnitMartingale (2 ^ e) (F.ds e) w)
      dsimp only [term, B]; omega
    have hacc_log : ∀ i ≤ Km, ratMaxLog (acc i) ≤ (i + 1) * (B + 2) := by
      intro i
      induction i with
      | zero =>
        intro _
        have h0 : acc 0 = (1 : ℚ) / 2 ^ Km := by simp [acc]
        rw [h0]
        have h1 := ratMaxLog_le_valSize_rat ((1 : ℚ) / 2 ^ Km)
        have h2 := valSize_ratHalfPow_le Km
        dsimp only [B]; omega
      | succ i ih =>
        intro hi; rw [hacc_step]
        have h1 := ratMaxLog_add_le (acc i) (term i)
        have h2 := ih (by omega)
        have h3 := le_trans (ratMaxLog_le_valSize_rat (term i)) (hterm_vs i (by omega))
        linarith
    have hacc_vs : ∀ i ≤ Km, valSize (.rat (acc i)) ≤ 96 * L * M := by
      intro i hi
      have h1 := valSize_rat_le_ratMaxLog (acc i)
      have h2 := hacc_log i hi
      have hB_le : B + 2 ≤ 21 * M := by dsimp only [B]; omega
      have h3 : 2 * ((i + 1) * (B + 2)) ≤ 84 * L * M := by
        have hiL : i + 1 ≤ 2 * L := by omega
        calc 2 * ((i + 1) * (B + 2)) ≤ 2 * ((2 * L) * (21 * M)) :=
              Nat.mul_le_mul_left 2 (Nat.mul_le_mul hiL hB_le)
          _ = 84 * L * M := by ring
      have h1LM : 1 ≤ L * M := Nat.mul_pos hL1 h1M
      have : 96 * L * M = 84 * L * M + 12 * (L * M) := by ring
      omega
    have hbody_ok : ∀ e < Km,
        RunsIn (fun _ => false) loopBody [.nat e, .rat (acc e), .word w] (.rat (acc (e + 1)))
          (Cstep * L * M) := by
      intro e he
      have h2e_le : 2 ^ e ≤ n + 1 := by
        have hel : e ≤ Nat.log 2 (n + 1) := by dsimp only [Km, Kfn] at he; omega
        exact le_trans (Nat.pow_le_pow_right (by omega) hel)
          (Nat.pow_log_le_self 2 (by omega : n + 1 ≠ 0))
      have hvse : valSize (.nat e) ≤ M := by have := log2_le_self e; simp [valSize]; omega
      have hvs2e : valSize (.nat (2 ^ e)) ≤ M := by
        simp [valSize, Nat.log_pow (by omega : 1 < 2)]; omega
      have hvsn : valSize (.nat n) ≤ M := by have := log2_le_self n; simp [valSize]; omega
      have hvsw : valSize (.word w) ≤ M := by simp [valSize]; omega
      let envB : List Val := [.nat e, .rat (acc e), .word w]
      have hv0 := runsIn_var (fun _ => false) envB 0
      have hv1 := runsIn_var (fun _ => false) envB 1
      have hv2 := runsIn_var (fun _ => false) envB 2
      simp only [envB, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some] at hv0 hv1 hv2
      have hpow2 := runsIn_unop (op := .natPow2) hv0
      simp only [evalUnaryOp] at hpow2
      have hwl := runsIn_unop (op := .wordLen) hv2
      simp only [evalUnaryOp] at hwl
      have hcond := runsIn_binop (op := .natLe) hwl hpow2
      simp only [evalBinOp] at hcond
      have hdel_runs : RunsIn (fun _ => false) delExpr envB
          (.rat (delayUnitMartingale (2 ^ e) (F.ds e) w)) ((2 * Cp + 8) * M) := by
        have hite := runsIn_ite (b := decide (n ≤ 2 ^ e))
          (t := .unop .ratOfNat (.constNat 1))
          (e := .letIn dBase (.ite (.unop .ratIsZero (.var 0)) (.unop .ratOfNat (.constNat 1))
            (.binop .ratDiv (callPureProg F.prog (p2FuelProg F.c F.k (.unop .wordLen (.var 3)))
              (.binop .mkPair (.var 1) (.var 3))) (.var 0))))
          (vt := .rat (1 : ℚ)) (ve := .rat (delayUnitMartingale (2 ^ e) (F.ds e) w))
          (ct := 8) (ce := (2 * Cp) * M) hcond ?_ ?_
        · have heq : (if decide (n ≤ 2 ^ e) then Val.rat (1 : ℚ) else
              Val.rat (delayUnitMartingale (2 ^ e) (F.ds e) w)) =
              Val.rat (delayUnitMartingale (2 ^ e) (F.ds e) w) := by
            by_cases hle : n ≤ 2 ^ e
            · simp [hle, delayUnitMartingale, n]
            · simp [hle]
          rw [heq] at hite
          refine runsIn_mono ?_ hite
          have hvsb : valSize (.bool (decide (n ≤ 2 ^ e))) = 1 := valSize_bool _
          have h8le : 8 ≤ 2 * Cp * M := by
            have hCp32 : 32 ≤ Cp := by dsimp only [Cp]; omega
            nlinarith
          rw [max_eq_right h8le]
          have : (2 * Cp + 8) * M = 2 * Cp * M + 8 * M := by ring
          dsimp only [n] at hvsn hvsb
          omega
        · intro _
          have h1 := runsIn_unop (op := .ratOfNat) (runsIn_constNat (fun _ => false) envB 1)
          simpa [evalUnaryOp] using runsIn_mono (by simp [evalUnaryOp, valSize]) h1
        · intro hne
          have hlt : 2 ^ e < n := by simp at hne; omega
          have hw_len : (w.take (2 ^ e)).length = 2 ^ e := by simp [n, le_of_lt hlt]
          have hwtake := runsIn_binop (op := .wordTake) hpow2 hv2
          simp only [evalBinOp] at hwtake
          have hpairB := runsIn_binop (op := .mkPair) hv0 hwtake
          simp only [evalBinOp] at hpairB
          have hlog_le : Nat.log 2 (2 ^ e + 2) + 1 ≤ L :=
            Nat.succ_le_succ (Nat.log_mono_right (by omega))
          have hexp_b : F.c * (Nat.log 2 (2 ^ e + 2) + 1) ^ F.k ≤ M :=
            le_trans (le_trans (Nat.mul_le_mul_left F.c (Nat.pow_le_pow_left hlog_le F.k)) hE_le)
              hE2M
          have hpfB := p2FuelProg_cost_le hpow2 F.c F.k h1M (by omega) (by omega) hexp_b
          have hbase_f := F.computes e (w.take (2 ^ e)) (by rw [hw_len])
          rw [hw_len] at hbase_f
          have hbase_call := runsIn_callPureProg hpfB hpairB hbase_f
          set base := F.ds e (w.take (2 ^ e))
          let envL : List Val := .rat base :: envB
          have hlv0 := runsIn_var (fun _ => false) envL 0
          have hlv1 := runsIn_var (fun _ => false) envL 1
          have hlv3 := runsIn_var (fun _ => false) envL 3
          simp only [envL, envB, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD_some] at hlv0 hlv1 hlv3
          have hisz := runsIn_unop (op := .ratIsZero) hlv0
          simp only [evalUnaryOp] at hisz
          have hbase_vs : valSize (.rat base) ≤ M :=
            le_trans hbase_f.valSize_le
              (le_trans (Nat.pow_le_pow_right (by omega)
                (Nat.mul_le_mul_left F.c (Nat.pow_le_pow_left hlog_le F.k))) h2E)
          have hinner_ite := runsIn_ite (b := decide (base = 0))
            (t := .unop .ratOfNat (.constNat 1))
            (e := .binop .ratDiv (callPureProg F.prog
              (p2FuelProg F.c F.k (.unop .wordLen (.var 3)))
              (.binop .mkPair (.var 1) (.var 3))) (.var 0))
            (vt := .rat (1 : ℚ)) (ve := .rat (F.ds e w / base))
            (ct := 8) (ce := Cp * M) hisz ?_ ?_
          · have hlet := runsIn_letIn hbase_call hinner_ite
            have hval_eq : (if decide (base = 0) then Val.rat (1 : ℚ) else
                Val.rat (F.ds e w / base)) =
                Val.rat (delayUnitMartingale (2 ^ e) (F.ds e) w) := by
              have hnot : ¬(w.length ≤ 2 ^ e) := by omega
              unfold delayUnitMartingale; dsimp only
              by_cases hz : base = 0 <;> simp [hnot, hz, base]
            rw [hval_eq] at hlet
            refine runsIn_mono ?_ hlet
            have hvswt : valSize (.word (w.take (2 ^ e))) ≤ M := by simp [valSize]; omega
            have hvs_pB : valSize (.pair (.nat e) (.word (w.take (2 ^ e)))) ≤ 3 * M := by
              rw [valSize_pair]; omega
            have hpbase_vs : valSize (.pair (.bool true) (.rat base)) ≤ M + 2 := by
              rw [valSize_pair, valSize_bool]; omega
            have hfb_le : 2 ^ (F.c * (Nat.log 2 (2 ^ e + 2) + 1) ^ F.k) ≤ M :=
              le_trans (Nat.pow_le_pow_right (by omega)
                (Nat.mul_le_mul_left F.c (Nat.pow_le_pow_left hlog_le F.k))) h2E
            have hvsb_z : valSize (.bool (decide (base = 0))) = 1 := valSize_bool _
            have h8le : 8 ≤ Cp * M := by
              have hCp32 : 32 ≤ Cp := by dsimp only [Cp]; omega
              nlinarith
            rw [max_eq_right h8le]
            have hpe1 : valSize (.nat (encodeWordProg F.prog)) ≤
                valSize (.nat (encodeWordProg F.prog)) * M := Nat.le_mul_of_pos_right _ h1M
            have hCf_eq : (valSize (.nat F.c) + F.k * (24 + 4 * F.k) + 16) * M = Cf * M := rfl
            have hCp_exp : 2 * Cp * M = Cp * M + valSize (.nat (encodeWordProg F.prog)) * M +
                Cf * M + 32 * M := by dsimp only [Cp]; ring
            linarith [hvse, hvs2e, hvsw, hvswt, hvs_pB, hbase_vs, hpbase_vs, hfb_le, hvsb_z,
              hpe1, hCf_eq, hCp_exp, h1M]
          · intro _
            have h1 := runsIn_unop (op := .ratOfNat) (runsIn_constNat (fun _ => false) envL 1)
            simpa [evalUnaryOp] using runsIn_mono (by simp [evalUnaryOp, valSize]) h1
          · intro _
            have hwl3 := runsIn_unop (op := .wordLen) hlv3
            simp only [evalUnaryOp] at hwl3
            have hpairF := runsIn_binop (op := .mkPair) hlv1 hlv3
            simp only [evalBinOp] at hpairF
            have hpfF := p2FuelProg_cost_le hwl3 F.c F.k h1M
              (by dsimp only [n] at hvsn; omega) hn2M (le_trans hE_le hE2M)
            have hfull_call := runsIn_callPureProg hpfF hpairF (F.computes e w (by omega))
            have hdiv := runsIn_binop (op := .ratDiv) hfull_call hlv0
            simp only [evalBinOp] at hdiv
            refine runsIn_mono ?_ hdiv
            have hvs_pF : valSize (.pair (.nat e) (.word w)) ≤ 3 * M := by
              rw [valSize_pair]; omega
            have hfull_vs : valSize (.rat (F.ds e w)) ≤ M :=
              le_trans (F.computes e w (by omega)).valSize_le h2E
            have hpfull_vs : valSize (.pair (.bool true) (.rat (F.ds e w))) ≤ M + 2 := by
              rw [valSize_pair, valSize_bool]; omega
            have hdiv_vs : valSize (.rat (F.ds e w / base)) ≤ 2 * M + 2 := by
              have := valSize_ratDiv_le (F.ds e w) base; omega
            have hpe1 : valSize (.nat (encodeWordProg F.prog)) ≤
                valSize (.nat (encodeWordProg F.prog)) * M := Nat.le_mul_of_pos_right _ h1M
            have hCf_eq : (valSize (.nat F.c) + F.k * (24 + 4 * F.k) + 16) * M = Cf * M := rfl
            have hCp_exp : Cp * M = valSize (.nat (encodeWordProg F.prog)) * M +
                Cf * M + 32 * M := by dsimp only [Cp]; ring
            dsimp only [E] at h2E
            linarith [hvse, hvsw, hvs_pF, hbase_vs, hfull_vs, hpfull_vs, hdiv_vs, hpe1, hCf_eq,
              hCp_exp, h2E, h1M]
      have hsucc := runsIn_unop (op := .natSucc) hv0
      simp only [evalUnaryOp] at hsucc
      have hhp := runsIn_unop (op := .ratHalfPow) hsucc
      simp only [evalUnaryOp] at hhp
      have hterm_runs := runsIn_binop (op := .ratMul) hhp hdel_runs
      simp only [evalBinOp] at hterm_runs
      have hadd := runsIn_binop (op := .ratAdd) hv1 hterm_runs
      simp only [evalBinOp] at hadd
      have hadd_eq : acc e + ((1 : ℚ) / 2 ^ (e + 1)) * delayUnitMartingale (2 ^ e) (F.ds e) w =
          acc (e + 1) := (hacc_step e).symm
      rw [hadd_eq] at hadd
      refine runsIn_mono ?_ hadd
      have hvse1 : valSize (.nat (e + 1)) ≤ 2 * M := by
        have := log2_le_self (e + 1); simp [valSize]; omega
      have hvshp : valSize (.rat ((1 : ℚ) / 2 ^ (e + 1))) ≤ 4 * M := by
        have := valSize_ratHalfPow_le (e + 1); omega
      have hvs_term : valSize (.rat (term e)) ≤ 19 * M := by
        have := hterm_vs e he; dsimp only [B] at this; omega
      have hvs_a1 := hacc_vs e (by omega)
      have hvs_a2 := hacc_vs (e + 1) (by omega)
      have hM_LM : M ≤ L * M := Nat.le_mul_of_pos_left M hL1
      have h2Cp : (2 * Cp + 8) * M ≤ (2 * Cp + 8) * (L * M) := Nat.mul_le_mul_left _ hM_LM
      have hCs : Cstep * L * M = (2 * Cp + 8) * (L * M) + 248 * (L * M) := by
        dsimp only [Cstep]; ring
      change _ + (_ + _ + _ + _ + valSize (.rat (term e)) + _) + _ + _ ≤ _
      have : 96 * L * M = 96 * (L * M) := by ring
      omega
    have hv0w := runsIn_var0 (fun _ => false) (.word w) []
    have hwlw := runsIn_unop (op := .wordLen) hv0w
    simp only [evalUnaryOp] at hwlw
    have hadd1 := runsIn_binop (op := .natAdd) hwlw (runsIn_constNat (fun _ => false) [.word w] 1)
    simp only [evalBinOp] at hadd1
    have hlogw := runsIn_unop (op := .natLog2) hadd1
    simp only [evalUnaryOp] at hlogw
    have hcnt := runsIn_unop (op := .natSucc) hlogw
    simp only [evalUnaryOp] at hcnt
    have hinit := runsIn_unop (op := .ratHalfPow) hcnt
    simp only [evalUnaryOp] at hinit
    have hu_raw := runsIn_foldNat_inv (fun i => .rat (acc i)) hcnt
      (by simpa [acc, Km, Kfn, n] using hinit) hbody_ok
    rw [hacc_end] at hu_raw
    refine runsIn_mono ?_ hu_raw
    have hvsw : valSize (.word w) ≤ M := by simp [valSize]; omega
    have hvsn : valSize (.nat n) ≤ M := by have := log2_le_self n; simp [valSize]; omega
    have hv1 : valSize (.nat 1) = 1 := by simp [valSize]
    have hvsn1 : valSize (.nat (n + 1)) ≤ M := by
      have := log2_le_self (n + 1); simp [valSize]; omega
    have hvlog : valSize (.nat (Nat.log 2 (n + 1))) ≤ 2 * M := by
      have h1 := log2_le_self (Nat.log 2 (n + 1))
      have h2 : Nat.log 2 (n + 1) ≤ Km := by dsimp only [Km, Kfn]; omega
      simp [valSize]; omega
    have hvkm : valSize (.nat Km) ≤ 2 * M := by
      have := log2_le_self Km; simp [valSize]; omega
    have hvshp : valSize (.rat ((1 : ℚ) / 2 ^ Km)) ≤ 4 * M := by
      have := valSize_ratHalfPow_le Km; omega
    rw [one_div] at hvshp
    have hKm_mul : Km * (Cstep * L * M + 1) ≤ (Cstep + 1) * L * L * M := by
      have h1 : Cstep * L * M + 1 ≤ (Cstep + 1) * L * M := by
        have : 1 ≤ L * M := Nat.mul_pos hL1 h1M
        have : (Cstep + 1) * L * M = Cstep * L * M + L * M := by ring
        omega
      calc Km * (Cstep * L * M + 1) ≤ L * ((Cstep + 1) * L * M) := Nat.mul_le_mul hKm_le h1
        _ = (Cstep + 1) * L * L * M := by ring
    have hM_LLM : M ≤ L * L * M := by
      have h1 : 1 ≤ L * L := Nat.mul_pos hL1 hL1
      calc M = 1 * M := (one_mul M).symm
        _ ≤ (L * L) * M := Nat.mul_le_mul_right M h1
        _ = L * L * M := rfl
    clear hbody_ok hacc_vs hacc_log hterm_vs hacc_step hacc_end
    have hraw_le : (Cstep + 32) * (L * L * M) ≤ 2 ^ (C * L ^ K) := by
      have hCs2 : Cstep + 32 ≤ 2 ^ (Cstep + 32) := nat_le_two_pow _
      have hLL : L * L ≤ 2 ^ (2 * L) := by
        rw [two_mul, pow_add]; exact Nat.mul_le_mul (nat_le_two_pow L) (nat_le_two_pow L)
      have hLK1 : 1 ≤ L ^ K := Nat.one_le_pow _ _ hL1
      have hLK_ge : L ^ (F.k + 1) ≤ L ^ K := Nat.pow_le_pow_right hL1 (by dsimp only [K]; omega)
      have hL_LK : L ≤ L ^ K :=
        le_trans (by simpa using Nat.pow_le_pow_right hL1 (by omega : 1 ≤ F.k + 1)) hLK_ge
      have hE2_LK : E2 ≤ (F.c + 2) * L ^ K := Nat.mul_le_mul_left _ hLK_ge
      have hC_ge : Cstep + 32 ≤ (Cstep + 32) * L ^ K := Nat.le_mul_of_pos_right _ hLK1
      have hC_exp2 : C * L ^ K = (Cstep + 32) * L ^ K + (4 * F.c + K + 4) * L ^ K := by
        dsimp only [C]; ring
      have hsum_K : (F.c + 2) * L ^ K + 2 * L ^ K ≤ (4 * F.c + K + 4) * L ^ K := by
        have hle : F.c + 2 + 2 ≤ 4 * F.c + K + 4 := by omega
        calc (F.c + 2) * L ^ K + 2 * L ^ K = (F.c + 2 + 2) * L ^ K := by ring
          _ ≤ (4 * F.c + K + 4) * L ^ K := Nat.mul_le_mul_right _ hle
      have hexp_le : Cstep + 32 + 2 * L + E2 ≤ C * L ^ K := by
        linarith [hC_ge, hL_LK, hE2_LK, hC_exp2, hsum_K]
      calc (Cstep + 32) * (L * L * M) = (Cstep + 32) * (L * L) * 2 ^ E2 := by ring
        _ ≤ 2 ^ (Cstep + 32) * 2 ^ (2 * L) * 2 ^ E2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul hCs2 hLL)
        _ = 2 ^ (Cstep + 32 + 2 * L + E2) := by rw [← pow_add, ← pow_add]
        _ ≤ 2 ^ (C * L ^ K) := Nat.pow_le_pow_right (by omega) hexp_le
    refine le_trans ?_ hraw_le
    have hsplit : (Cstep + 32) * (L * L * M) = (Cstep + 1) * L * L * M + 31 * (L * L * M) := by ring
    dsimp only [Km, Kfn, n] at hvsn hvsn1 hvlog hvkm hvshp hKm_mul
    linarith [hvsw, hvsn, hv1, hvsn1, hvlog, hvkm, hvshp, hKm_mul, hM_LLM, hsplit, h1M]
  refine ⟨⟨truncatedUnionMartingale starts F.ds Kfn, hu_mart, uProg, huof, C, K, hu_runs⟩, ?_⟩
  intro L hL
  rcases Set.mem_iUnion.mp hL with ⟨e, he⟩
  exact succeeds_truncatedUnionMartingale F.isMart
    (fun i => ⟨2 ^ i, fun m hm => by
      dsimp only [Kfn]
      have hlog : i ≤ Nat.log 2 (m + 1) :=
        (Nat.le_log_iff_pow_le (by norm_num : 1 < 2) (by omega)).mpr (by omega)
      omega⟩) he

/-! ## Section 2: Exact Query-Subset Martingale & Short-Query Bucket Pigeonhole -/

/-- Number of truth assignments `u : Fin qs.length → Bool` satisfying `P u = true` and agreeing
with `w` on every query `qs[j]` whose `wordToNat` index is `< w.length`. -/
def querySubsetCount (qs : List Word) (P : (Fin qs.length → Bool) → Bool) (w : List Bool) : ℕ :=
  (Finset.univ.filter fun u : Fin qs.length → Bool =>
    P u = true ∧ ∀ j : Fin qs.length, wordToNat qs[j] < w.length →
      u j = w.getD (wordToNat qs[j]) false).card

/-- Number of query positions in `qs` already revealed inside prefix `w`. -/
def queryKnownCount (qs : List Word) (w : List Bool) : ℕ :=
  (Finset.univ.filter fun j : Fin qs.length => wordToNat qs[j] < w.length).card

/-- Exact rational martingale betting solely on the finite query subset `qs` for event `P`:
constant `1` before the minimum query index, conditionally doubling/reweighting ONLY at bit
positions `wordToNat y` (`y ∈ qs`), and constant after the maximum query index. -/
def querySubsetMartingale (qs : List Word) (P : (Fin qs.length → Bool) → Bool) : RatMartingale :=
  fun w =>
    let total := (Finset.univ.filter fun u : Fin qs.length → Bool => P u = true).card
    if total = 0 then 1
    else (2 : ℚ) ^ (queryKnownCount qs w) * (querySubsetCount qs P w : ℚ) / (total : ℚ)

/-- `querySubsetMartingale` is an exact rational martingale whenever `qs` has no duplicate words,
equals `1` before `lo` if every query has `lo ≤ wordToNat y`, is constant after `hi` if every
query has `wordToNat y < hi`, and achieves capital `2^|qs| / total ≥ 2` on any minority event. -/
theorem isMartingale_querySubsetMartingale {qs : List Word} (hnd : qs.Nodup)
    (P : (Fin qs.length → Bool) → Bool) :
    IsMartingale (querySubsetMartingale qs P) ∧
    (∀ (lo : ℕ) (w : List Bool), (∀ y ∈ qs, lo ≤ wordToNat y) → w.length ≤ lo →
      querySubsetMartingale qs P w = 1) ∧
    (∀ (hi : ℕ) (w : List Bool) (b : Bool), (∀ y ∈ qs, wordToNat y < hi) → hi ≤ w.length →
      querySubsetMartingale qs P (w ++ [b]) = querySubsetMartingale qs P w) ∧
    (∀ (hi : ℕ) (w : List Bool), (∀ y ∈ qs, wordToNat y < hi) → hi ≤ w.length →
      P (fun j : Fin qs.length => w.getD (wordToNat qs[j]) false) = true →
      2 * (Finset.univ.filter fun u : Fin qs.length → Bool => P u = true).card ≤ 2 ^ qs.length →
      (2 : ℚ) ≤ querySubsetMartingale qs P w) := by
  set total := (Finset.univ.filter fun u : Fin qs.length → Bool => P u = true).card
  have hinj : ∀ j₁ j₂ : Fin qs.length, wordToNat qs[j₁] = wordToNat qs[j₂] → j₁ = j₂ := by
    intro j₁ j₂ heq
    have hweq : qs[j₁] = qs[j₂] := wordToNat_injective heq
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hweq)
  have hno_hit : ∀ (w : List Bool) (b : Bool),
      (∀ j : Fin qs.length, wordToNat qs[j] ≠ w.length) →
      queryKnownCount qs (w ++ [b]) = queryKnownCount qs w ∧
      querySubsetCount qs P (w ++ [b]) = querySubsetCount qs P w := by
    intro w b hne
    constructor
    · unfold queryKnownCount; congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.length_append, List.length_singleton]
      have := hne j; omega
    · unfold querySubsetCount; congr 1; ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.length_append, List.length_singleton]
      refine and_congr_right fun _ => forall_congr' fun j => ?_
      have hjne := hne j
      by_cases hlt : wordToNat qs[j] < w.length
      · have hlt' : wordToNat qs[j] < w.length + 1 := by omega
        simp only [hlt, hlt', forall_const, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
      · exact ⟨fun _ h => absurd h hlt, fun _ h => absurd h (by omega)⟩
  have hhit : ∀ (w : List Bool) (j₀ : Fin qs.length), wordToNat qs[j₀] = w.length →
      (∀ b : Bool, queryKnownCount qs (w ++ [b]) = queryKnownCount qs w + 1) ∧
      querySubsetCount qs P (w ++ [false]) + querySubsetCount qs P (w ++ [true]) =
        querySubsetCount qs P w := by
    intro w j₀ hj₀
    constructor
    · intro b
      unfold queryKnownCount
      have hset : (Finset.univ.filter fun j : Fin qs.length => wordToNat qs[j] < (w ++ [b]).length) =
          insert j₀ (Finset.univ.filter fun j : Fin qs.length => wordToNat qs[j] < w.length) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          List.length_append, List.length_singleton]
        constructor
        · intro hlt
          by_cases hlt' : wordToNat qs[j] < w.length
          · exact Or.inr hlt'
          · exact Or.inl (hinj j j₀ (by omega))
        · rintro (rfl | hlt') <;> omega
      rw [hset, Finset.card_insert_of_notMem (by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Nat.not_lt.mpr (le_of_eq hj₀.symm))]
    · let S := Finset.univ.filter fun u : Fin qs.length → Bool =>
        P u = true ∧ ∀ j : Fin qs.length, wordToNat qs[j] < w.length →
          u j = w.getD (wordToNat qs[j]) false
      have hS : ∀ b : Bool, (Finset.univ.filter fun u : Fin qs.length → Bool =>
          P u = true ∧ ∀ j : Fin qs.length, wordToNat qs[j] < (w ++ [b]).length →
            u j = (w ++ [b]).getD (wordToNat qs[j]) false) = S.filter (fun u => u j₀ = b) := by
        intro b; ext u; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and,
          List.length_append, List.length_singleton]
        constructor
        · rintro ⟨hP, hall⟩
          refine ⟨⟨hP, fun j hj => ?_⟩, ?_⟩
          · have h1 := hall j (by omega)
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hj] at h1
            rw [List.getD_eq_getElem?_getD]; exact h1
          · have h1 := hall j₀ (by omega)
            rw [hj₀, List.getD_eq_getElem?_getD,
              List.getElem?_append_right (le_refl w.length)] at h1
            simpa using h1
        · rintro ⟨⟨hP, hall⟩, hjb⟩
          refine ⟨hP, fun j hj => ?_⟩
          by_cases hlt : wordToNat qs[j] < w.length
          · have h1 := hall j hlt
            rw [List.getD_eq_getElem?_getD] at h1
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]; exact h1
          · have hjeq : j = j₀ := hinj j j₀ (by omega)
            subst hjeq
            rw [hj₀, List.getD_eq_getElem?_getD,
              List.getElem?_append_right (le_refl w.length)]
            simpa using hjb
      unfold querySubsetCount
      rw [hS false, hS true]
      have hdisj : Disjoint (S.filter fun u => u j₀ = false) (S.filter fun u => u j₀ = true) :=
        Finset.disjoint_filter.mpr fun _ _ h0 h1 => by rw [h0] at h1; cases h1
      rw [← Finset.card_union_of_disjoint hdisj]
      change (S.filter (fun u => u j₀ = false) ∪ S.filter (fun u => u j₀ = true)).card = S.card
      congr 1; ext u; simp only [Finset.mem_union, Finset.mem_filter]; cases u j₀ <;> simp
  refine ⟨⟨fun w => ?_, fun w => ?_⟩, ?_, ?_, ?_⟩
  · unfold querySubsetMartingale; dsimp only; split_ifs <;> positivity
  · unfold querySubsetMartingale; dsimp only
    split_ifs with h0
    · ring
    · by_cases hex : ∃ j₀ : Fin qs.length, wordToNat qs[j₀] = w.length
      · rcases hex with ⟨j₀, hj₀⟩
        obtain ⟨hk, hsp⟩ := hhit w j₀ hj₀
        have hspq : (querySubsetCount qs P (w ++ [false]) : ℚ) +
            (querySubsetCount qs P (w ++ [true]) : ℚ) = (querySubsetCount qs P w : ℚ) := by
          exact_mod_cast hsp
        rw [hk false, hk true, pow_succ]
        calc 2 * ((2 : ℚ) ^ queryKnownCount qs w * (querySubsetCount qs P w : ℚ) / (total : ℚ))
            = 2 * ((2 : ℚ) ^ queryKnownCount qs w * ((querySubsetCount qs P (w ++ [false]) : ℚ) +
                (querySubsetCount qs P (w ++ [true]) : ℚ)) / (total : ℚ)) := by rw [← hspq]
          _ = (2 : ℚ) ^ queryKnownCount qs w * 2 * (querySubsetCount qs P (w ++ [false]) : ℚ) /
                (total : ℚ) +
              (2 : ℚ) ^ queryKnownCount qs w * 2 * (querySubsetCount qs P (w ++ [true]) : ℚ) /
                (total : ℚ) := by ring
      · push Not at hex
        have h0' := hno_hit w false hex
        have h1' := hno_hit w true hex
        rw [h0'.1, h0'.2, h1'.1, h1'.2]; ring
  · intro lo w hlo hw
    unfold querySubsetMartingale; dsimp only
    split_ifs with h0
    · rfl
    · have hnone : ∀ j : Fin qs.length, ¬(wordToNat qs[j.1] < w.length) := fun j => by
        have := hlo qs[j.1] (List.getElem_mem j.2); omega
      have hk : queryKnownCount qs w = 0 := by
        unfold queryKnownCount
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _; exact hnone j
      have hc : querySubsetCount qs P w = total := by
        unfold querySubsetCount; congr 1; ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨And.left, fun hP => ⟨hP, fun j hj => absurd hj (hnone j)⟩⟩
      rw [hk, hc, pow_zero, one_mul]
      exact div_self (Nat.cast_ne_zero.mpr h0)
  · intro hi w b hhi hw
    have hne : ∀ j : Fin qs.length, wordToNat qs[j.1] ≠ w.length := fun j => by
      have := hhi qs[j.1] (List.getElem_mem j.2); omega
    have hnh := hno_hit w b hne
    unfold querySubsetMartingale; dsimp only
    split_ifs <;> simp [hnh.1, hnh.2]
  · intro hi w hhi hw hPw hmin
    have hall : ∀ j : Fin qs.length, wordToNat qs[j.1] < w.length := fun j =>
      lt_of_lt_of_le (hhi qs[j.1] (List.getElem_mem j.2)) hw
    let u0 : Fin qs.length → Bool := fun j => w.getD (wordToNat qs[j]) false
    have hpos : 0 < total := Finset.card_pos.mpr ⟨u0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPw⟩⟩
    have hk : queryKnownCount qs w = qs.length := by
      unfold queryKnownCount
      have hfilt : (Finset.univ.filter fun j : Fin qs.length => wordToNat qs[j] < w.length) =
          Finset.univ := Finset.filter_true_of_mem (fun j _ => hall j)
      rw [hfilt, Finset.card_univ, Fintype.card_fin]
    have hc : querySubsetCount qs P w = 1 := by
      unfold querySubsetCount
      have heq : (Finset.univ.filter fun u : Fin qs.length → Bool =>
          P u = true ∧ ∀ j : Fin qs.length, wordToNat qs[j] < w.length →
            u j = w.getD (wordToNat qs[j]) false) = {u0} := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨_, h⟩; funext j; exact h j (hall j)
        · rintro rfl; exact ⟨hPw, fun _ _ => rfl⟩
      rw [heq, Finset.card_singleton]
    unfold querySubsetMartingale; dsimp only
    rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega)), hk, hc]
    simp only [Nat.cast_one, mul_one]
    have hposq : (0 : ℚ) < (total : ℚ) := Nat.cast_pos.mpr hpos
    rw [le_div_iff₀ hposq]
    have hq : 2 * (total : ℚ) ≤ (2 : ℚ) ^ qs.length := by exact_mod_cast hmin
    linarith

/-- Largest integer `q ≤ n` satisfying `q ^ α.den ≤ C * (n + 1) ^ α.num.toNat`. -/
def qBound (α : ℚ) (C n : ℕ) : ℕ :=
  (List.range (n + 1)).foldl
    (fun acc q => if q ^ α.den ≤ C * (n + 1) ^ α.num.toNat then q else acc) 0

/-- Short-query length threshold `shortLen α C n := n / (4 * (qBound α C n + 1))`. -/
def shortLen (α : ℚ) (C n : ℕ) : ℕ :=
  n / (4 * (qBound α C n + 1))

/-- Exact characterization of `qBound α C n`. -/
theorem qBound_spec (α : ℚ) (C n : ℕ) :
    (qBound α C n) ^ α.den ≤ C * (n + 1) ^ α.num.toNat ∧
    ∀ q ≤ n, q ^ α.den ≤ C * (n + 1) ^ α.num.toNat → q ≤ qBound α C n := by
  have hfold : ∀ k : ℕ,
      let v := (List.range k).foldl
        (fun acc q => if q ^ α.den ≤ C * (n + 1) ^ α.num.toNat then q else acc) 0
      v ^ α.den ≤ C * (n + 1) ^ α.num.toNat ∧
      ∀ q < k, q ^ α.den ≤ C * (n + 1) ^ α.num.toNat → q ≤ v := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, fun q hq => by omega⟩
      have hd : α.den ≠ 0 := α.den_nz
      simp [zero_pow hd]
    | succ k ih =>
      dsimp only at ih ⊢
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      split_ifs with hk
      · exact ⟨hk, fun q hq _ => by omega⟩
      · refine ⟨ih.1, fun q hq hqpow => ?_⟩
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hq) with hlt | rfl
        · exact ih.2 q hlt hqpow
        · exact absurd hqpow hk
  have h := hfold (n + 1)
  exact ⟨h.1, fun q hqn hqpow => h.2 q (by omega) hqpow⟩

/-- For any rational `0 ≤ α < 1` and constant `C`, `qBound α C n` is strictly sublinear in `n`, and
`shortLen α C n` grows as a positive fractional power (`n ≤ poly(shortLen α C n + 1)`). -/
theorem shortLen_poly_inv_bound {α : ℚ} (hα0 : 0 ≤ α) (hα1 : α < 1) (C n : ℕ) :
    n ≤ 16 ^ α.den * (C + 1) * (shortLen α C n + 1) ^ α.den := by
  set d := α.den
  set p := α.num.toNat
  set q := qBound α C n
  have hd_pos : 0 < d := α.den_pos
  have hp_lt : p < d := by
    have hnum_nonneg : 0 ≤ α.num := Rat.num_nonneg.mpr hα0
    have hlt : (α.num : ℚ) / (α.den : ℚ) < 1 := by simpa [Rat.num_div_den] using hα1
    have hdq : (0 : ℚ) < (α.den : ℚ) := Nat.cast_pos.mpr hd_pos
    rw [div_lt_one hdq] at hlt
    have hlti : α.num < (α.den : ℤ) := by exact_mod_cast hlt
    omega
  have hqpow : q ^ d ≤ C * (n + 1) ^ p := (qBound_spec α C n).1
  have hq1_pow : (q + 1) ^ d ≤ 2 ^ d * (C + 1) * (n + 1) ^ p := by
    rcases eq_or_ne q 0 with hq0 | hqne
    · rw [hq0]; simp only [Nat.zero_add, one_pow]
      have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      have h2 : 1 ≤ (n + 1) ^ p := Nat.one_le_pow _ _ (by omega)
      have h3 : 1 ≤ 2 ^ d * (C + 1) := Nat.mul_pos h1 (by omega)
      exact Nat.mul_pos h3 h2
    · have hle : q + 1 ≤ 2 * q := by omega
      calc (q + 1) ^ d ≤ (2 * q) ^ d := Nat.pow_le_pow_left hle d
        _ = 2 ^ d * q ^ d := Nat.mul_pow 2 q d
        _ ≤ 2 ^ d * (C * (n + 1) ^ p) := Nat.mul_le_mul_left _ hqpow
        _ ≤ 2 ^ d * ((C + 1) * (n + 1) ^ p) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
        _ = 2 ^ d * (C + 1) * (n + 1) ^ p := by ring
  have hdiv : n ≤ (shortLen α C n + 1) * (4 * (q + 1)) := by
    have hpos : 0 < 4 * (q + 1) := by omega
    have hmod := Nat.div_add_mod n (4 * (q + 1))
    have hlt := Nat.mod_lt n hpos
    unfold shortLen
    nlinarith
  have hn_pow : n ^ d ≤ 8 ^ d * (C + 1) * (shortLen α C n + 1) ^ d * (n + 1) ^ p := by
    calc n ^ d ≤ ((shortLen α C n + 1) * (4 * (q + 1))) ^ d := Nat.pow_le_pow_left hdiv d
      _ = (shortLen α C n + 1) ^ d * (4 ^ d * (q + 1) ^ d) := by rw [Nat.mul_pow, Nat.mul_pow]
      _ ≤ (shortLen α C n + 1) ^ d * (4 ^ d * (2 ^ d * (C + 1) * (n + 1) ^ p)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hq1_pow)
      _ = (4 * 2) ^ d * (C + 1) * (shortLen α C n + 1) ^ d * (n + 1) ^ p := by
          rw [Nat.mul_pow]; ring
      _ = 8 ^ d * (C + 1) * (shortLen α C n + 1) ^ d * (n + 1) ^ p := by norm_num
  by_cases hn0 : n = 0
  · subst hn0; exact Nat.zero_le _
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    have h2p : (n + 1) ^ p ≤ 2 ^ d * n ^ p := by
      calc (n + 1) ^ p ≤ (2 * n) ^ p := Nat.pow_le_pow_left (by omega) p
        _ = 2 ^ p * n ^ p := Nat.mul_pow 2 n p
        _ ≤ 2 ^ d * n ^ p := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (le_of_lt hp_lt))
    have hmul : n ^ (d - p) * n ^ p ≤ (16 ^ d * (C + 1) * (shortLen α C n + 1) ^ d) * n ^ p := by
      have hsplit : n ^ (d - p) * n ^ p = n ^ d := by rw [← pow_add, Nat.sub_add_cancel (le_of_lt hp_lt)]
      rw [hsplit]
      calc n ^ d ≤ 8 ^ d * (C + 1) * (shortLen α C n + 1) ^ d * (2 ^ d * n ^ p) :=
            le_trans hn_pow (Nat.mul_le_mul_left _ h2p)
        _ = (8 * 2) ^ d * (C + 1) * (shortLen α C n + 1) ^ d * n ^ p := by rw [Nat.mul_pow]; ring
        _ = 16 ^ d * (C + 1) * (shortLen α C n + 1) ^ d * n ^ p := by norm_num
    have hdp : n ^ (d - p) ≤ 16 ^ d * (C + 1) * (shortLen α C n + 1) ^ d :=
      Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos hn_pos)
    have h1dp : n ≤ n ^ (d - p) := by
      calc n = n ^ 1 := (pow_one n).symm
        _ ≤ n ^ (d - p) := Nat.pow_le_pow_right hn_pos (by omega)
    exact le_trans h1dp hdp

/-- Explicit threshold beyond which `6 * (qBound α C n + 1) ≤ n` and every `≤_{n^α-tt}^p` bound
satisfies `bound n ≤ qBound α C n`. -/
theorem shortLen_sublinear_threshold {α : ℚ} (hα0 : 0 ≤ α) (hα1 : α < 1) (C n : ℕ)
    (hn : 24 ^ α.den * (C + 1) + 12 ≤ n) :
    6 * (qBound α C n + 1) ≤ n ∧
    ∀ b : ℕ, b ^ α.den ≤ C * (n + 1) ^ α.num.toNat → b ≤ qBound α C n := by
  set d := α.den
  set p := α.num.toNat
  have hd_pos : 0 < d := α.den_pos
  have hp_lt : p < d := by
    have hnum_nonneg : 0 ≤ α.num := Rat.num_nonneg.mpr hα0
    have hlt : (α.num : ℚ) / (α.den : ℚ) < 1 := by simpa [Rat.num_div_den] using hα1
    have hdq : (0 : ℚ) < (α.den : ℚ) := Nat.cast_pos.mpr hd_pos
    rw [div_lt_one hdq] at hlt
    have hlti : α.num < (α.den : ℤ) := by exact_mod_cast hlt
    omega
  have hn_pos : 0 < n := by omega
  have h2p : (n + 1) ^ p ≤ 2 ^ d * n ^ p := by
    calc (n + 1) ^ p ≤ (2 * n) ^ p := Nat.pow_le_pow_left (by omega) p
      _ = 2 ^ p * n ^ p := Nat.mul_pow 2 n p
      _ ≤ 2 ^ d * n ^ p := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (le_of_lt hp_lt))
  have hnd_ge : 24 ^ d * (C + 1) * n ^ p ≤ n ^ d := by
    have h1 : 24 ^ d * (C + 1) ≤ n := by omega
    have h2 : n ≤ n ^ (d - p) := by
      calc n = n ^ 1 := (pow_one n).symm
        _ ≤ n ^ (d - p) := Nat.pow_le_pow_right hn_pos (by omega)
    calc 24 ^ d * (C + 1) * n ^ p ≤ n ^ (d - p) * n ^ p :=
          Nat.mul_le_mul_right _ (le_trans h1 h2)
      _ = n ^ d := by rw [← pow_add, Nat.sub_add_cancel (le_of_lt hp_lt)]
  constructor
  · by_contra hlt
    push Not at hlt
    set q := qBound α C n
    have hq_pos : 1 ≤ q := by omega
    have hlt12 : n < 12 * q := by omega
    have hpow_lt : n ^ d < (12 * q) ^ d := Nat.pow_lt_pow_left hlt12 (by omega)
    have hqpow : q ^ d ≤ C * (n + 1) ^ p := (qBound_spec α C n).1
    have hup : (12 * q) ^ d ≤ 24 ^ d * C * n ^ p := by
      calc (12 * q) ^ d = 12 ^ d * q ^ d := Nat.mul_pow 12 q d
        _ ≤ 12 ^ d * (C * (n + 1) ^ p) := Nat.mul_le_mul_left _ hqpow
        _ ≤ 12 ^ d * (C * (2 ^ d * n ^ p)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2p)
        _ = (12 * 2) ^ d * C * n ^ p := by rw [Nat.mul_pow]; ring
        _ = 24 ^ d * C * n ^ p := by norm_num
    have hleC : 24 ^ d * C * n ^ p ≤ 24 ^ d * (C + 1) * n ^ p :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    omega
  · intro b hb
    have hbn : b ≤ n := by
      by_contra hgt
      push Not at hgt
      have hlt : n ^ d < b ^ d := Nat.pow_lt_pow_left (by omega) (by omega)
      have hup : C * (n + 1) ^ p ≤ 24 ^ d * (C + 1) * n ^ p := by
        have h2le : 2 ^ d ≤ 24 ^ d := Nat.pow_le_pow_left (by omega) d
        calc C * (n + 1) ^ p ≤ C * (2 ^ d * n ^ p) := Nat.mul_le_mul_left _ h2p
          _ ≤ (C + 1) * (24 ^ d * n ^ p) :=
              Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ h2le)
          _ = 24 ^ d * (C + 1) * n ^ p := by ring
      omega
    exact (qBound_spec α C n).2 b hbn hb

/-- First-occurrence deduplication of a list of words, matching the exact `foldl` algorithm
compiled into `WordProg`. -/
def dedupWords (xs : List Word) : List Word :=
  xs.foldl (fun acc y => if acc.contains y then acc else acc ++ [y]) []

/-- Membership, `Nodup`, and length properties of `dedupWords`. -/
theorem dedupWords_spec (xs : List Word) :
    (dedupWords xs).Nodup ∧
    (dedupWords xs).length ≤ xs.length ∧
    (∀ y : Word, y ∈ dedupWords xs ↔ y ∈ xs) := by
  have hgen : ∀ (ys acc : List Word), acc.Nodup →
      let res := ys.foldl (fun a y => if a.contains y then a else a ++ [y]) acc
      res.Nodup ∧ res.length ≤ acc.length + ys.length ∧
      (∀ w : Word, w ∈ res ↔ w ∈ acc ∨ w ∈ ys) := by
    intro ys
    induction ys with
    | nil =>
      intro acc hnd; simp [hnd]
    | cons y ys ih =>
      intro acc hnd
      simp only [List.foldl_cons]
      by_cases hc : acc.contains y = true
      · simp only [hc, ↓reduceIte]
        have hy : y ∈ acc := List.contains_iff_mem.mp hc
        obtain ⟨h1, h2, h3⟩ := ih acc hnd
        refine ⟨h1, by simp only [List.length_cons]; omega, fun w => ?_⟩
        rw [h3]; simp only [List.mem_cons]
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · rintro (h | rfl | h)
          · exact Or.inl h
          · exact Or.inl hy
          · exact Or.inr h
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        have hy : y ∉ acc := fun hm => hc (List.contains_iff_mem.mpr hm)
        have hnd' : (acc ++ [y]).Nodup := by
          rw [List.nodup_append]
          exact ⟨hnd, List.nodup_singleton y, fun a ha b hb => by
            simp only [List.mem_singleton] at hb; subst hb; exact fun heq => hy (heq ▸ ha)⟩
        obtain ⟨h1, h2, h3⟩ := ih (acc ++ [y]) hnd'
        refine ⟨h1, by
          simp only [List.length_append, List.length_cons, List.length_nil] at h2 ⊢; omega,
          fun w => ?_⟩
        rw [h3]; simp only [List.mem_append, List.mem_cons]
        tauto
  obtain ⟨h1, h2, h3⟩ := hgen xs [] List.nodup_nil
  refine ⟨h1, ?_, fun y => ?_⟩
  · unfold dedupWords; simpa only [List.length_nil, Nat.zero_add] using h2
  · unfold dedupWords; simpa only [List.not_mem_nil, false_or] using h3 y

/-- Deduplicated list of short queries (`|y| ≤ m`) issued by `qs`. -/
def shortQueries (m : ℕ) (qs : List Word) : List Word :=
  dedupWords (qs.filter fun y => decide (y.length ≤ m))

/-- Deduplicated list of long queries (`m < |y|`) issued by `qs`. -/
def longQueries (m : ℕ) (qs : List Word) : List Word :=
  dedupWords (qs.filter fun y => decide (m < y.length))

/-- Exact properties of `shortQueries` and `longQueries`. -/
theorem shortLongQueries_spec (m : ℕ) (qs : List Word) :
    (shortQueries m qs).Nodup ∧ (shortQueries m qs).length ≤ qs.length ∧
    (∀ y, y ∈ shortQueries m qs ↔ y ∈ qs ∧ y.length ≤ m) ∧
    (longQueries m qs).Nodup ∧ (longQueries m qs).length ≤ qs.length ∧
    (∀ y, y ∈ longQueries m qs ↔ y ∈ qs ∧ m < y.length) := by
  have hs := dedupWords_spec (qs.filter fun y => decide (y.length ≤ m))
  have hl := dedupWords_spec (qs.filter fun y => decide (m < y.length))
  refine ⟨hs.1, le_trans hs.2.1 (List.length_filter_le _ _), fun y => ?_,
    hl.1, le_trans hl.2.1 (List.length_filter_le _ _), fun y => ?_⟩
  · unfold shortQueries; rw [hs.2.2, List.mem_filter]; simp
  · unfold longQueries; rw [hl.2.2, List.mem_filter]; simp

/-- Extract the `j`-th bit of a natural-number bitmask `mask`. -/
def maskBit (mask j : ℕ) : Bool :=
  decide ((mask / 2 ^ j) % 2 = 1)

/-- Convert a bitmask `mask` into a `Word` (`List Bool`) of length `len`. -/
def bitsOfMask (len mask : ℕ) : List Bool :=
  (List.range len).map (maskBit mask)

/-- Length and element lookup of `bitsOfMask`. -/
theorem bitsOfMask_getD (len mask j : ℕ) (hj : j < len) :
    (bitsOfMask len mask).length = len ∧
    (bitsOfMask len mask).getD j false = maskBit mask j := by
  constructor
  · simp [bitsOfMask]
  · simp [bitsOfMask, List.getD_eq_getElem?_getD, hj]

/-- Encode a Boolean vector `f : Fin len → Bool` into its unique bitmask `< 2 ^ len`. -/
def maskOfBits : (len : ℕ) → (Fin len → Bool) → ℕ
  | 0, _ => 0
  | len + 1, f =>
      maskOfBits len (fun j => f j.castSucc) + if f (Fin.last len) then 2 ^ len else 0

/-- Exact bijection properties of `maskOfBits` and `maskBit`. -/
theorem maskOfBits_spec : ∀ (len : ℕ) (f : Fin len → Bool),
    maskOfBits len f < 2 ^ len ∧
    (∀ j : Fin len, maskBit (maskOfBits len f) j.1 = f j) ∧
    (∀ m < 2 ^ len, maskOfBits len (fun j => maskBit m j.1) = m) := by
  intro len
  induction len with
  | zero =>
    intro f
    refine ⟨by simp [maskOfBits], fun j => j.elim0, fun m hm => by simp [maskOfBits] at hm ⊢; omega⟩
  | succ len ih =>
    intro f
    set low := maskOfBits len (fun j => f j.castSucc)
    have hlow := ih (fun j => f j.castSucc)
    have hlt : maskOfBits (len + 1) f < 2 ^ (len + 1) := by
      simp only [maskOfBits, pow_succ]
      split_ifs <;> omega
    refine ⟨hlt, fun j => ?_, fun m hm => ?_⟩
    · simp only [maskOfBits]
      by_cases hlast : j.1 < len
      · have hj : j = (⟨j.1, hlast⟩ : Fin len).castSucc := Fin.ext rfl
        have hdiv : (low + if f (Fin.last len) then 2 ^ len else 0) / 2 ^ j.1 =
            low / 2 ^ j.1 + (if f (Fin.last len) then 2 ^ (len - j.1) else 0) := by
          split_ifs
          · have hmul : 2 ^ len = 2 ^ j.1 * 2 ^ (len - j.1) := by
              rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlast)]
            rw [hmul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)]
          · simp
        have heven : (if f (Fin.last len) then 2 ^ (len - j.1) else 0) % 2 = 0 := by
          split_ifs
          · have h1 : 1 ≤ len - j.1 := by omega
            have h2 : 2 ^ (len - j.1) = 2 * 2 ^ (len - j.1 - 1) := by
              rw [← pow_succ', Nat.sub_add_cancel h1]
            rw [h2]; omega
          · rfl
        have hmod : (low + if f (Fin.last len) then 2 ^ len else 0) / 2 ^ j.1 % 2 =
            low / 2 ^ j.1 % 2 := by rw [hdiv]; omega
        unfold maskBit
        change decide ((low + if f (Fin.last len) = true then 2 ^ len else 0) / 2 ^ j.1 % 2 = 1) = f j
        rw [hmod]
        have hbit := hlow.2.1 ⟨j.1, hlast⟩
        rw [hj]
        exact hbit
      · have hjeq : j = Fin.last len := Fin.ext (by rw [Fin.val_last]; omega)
        subst hjeq
        have hq : (low + if f (Fin.last len) then 2 ^ len else 0) / 2 ^ len =
            if f (Fin.last len) then 1 else 0 := by
          have hpos : 0 < 2 ^ len := Nat.two_pow_pos len
          split_ifs
          · have : low + 2 ^ len = low + 2 ^ len * 1 := by ring
            rw [this, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlow.1]
          · simpa using Nat.div_eq_of_lt hlow.1
        unfold maskBit
        change decide ((low + if f (Fin.last len) = true then 2 ^ len else 0) /
          2 ^ (Fin.last len).1 % 2 = 1) = f (Fin.last len)
        rw [Fin.val_last, hq]
        cases f (Fin.last len) <;> decide
    · have hm_lt : m % 2 ^ len < 2 ^ len := Nat.mod_lt m (Nat.two_pow_pos len)
      have hdiv2 : m / 2 ^ len < 2 := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos len)]; rw [pow_succ] at hm; omega
      have hbit_eq : ∀ j : Fin len, maskBit m j.1 = maskBit (m % 2 ^ len) j.1 := by
        intro j
        have hsplit : m = m % 2 ^ len + 2 ^ len * (m / 2 ^ len) := (Nat.mod_add_div m (2 ^ len)).symm
        have hmul : 2 ^ len = 2 ^ j.1 * 2 ^ (len - j.1) := by
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt j.2)]
        have hdiv : m / 2 ^ j.1 = (m % 2 ^ len) / 2 ^ j.1 + 2 ^ (len - j.1) * (m / 2 ^ len) := by
          calc m / 2 ^ j.1
              = (m % 2 ^ len + 2 ^ j.1 * (2 ^ (len - j.1) * (m / 2 ^ len))) / 2 ^ j.1 := by
                  rw [← mul_assoc, ← hmul, ← hsplit]
            _ = (m % 2 ^ len) / 2 ^ j.1 + 2 ^ (len - j.1) * (m / 2 ^ len) :=
                  Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)
        have h1 : 1 ≤ len - j.1 := by omega
        have h2 : 2 ^ (len - j.1) = 2 * 2 ^ (len - j.1 - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel h1]
        unfold maskBit
        rw [hdiv, h2, mul_assoc]
        have hmod2 : ((m % 2 ^ len) / 2 ^ j.1 + 2 * (2 ^ (len - j.1 - 1) * (m / 2 ^ len))) % 2 =
            (m % 2 ^ len) / 2 ^ j.1 % 2 := by omega
        rw [hmod2]
      simp only [maskOfBits, Fin.val_castSucc]
      have hlow_eq : maskOfBits len (fun j : Fin len => maskBit m j.1) = m % 2 ^ len := by
        have hfun : (fun j : Fin len => maskBit m j.1) =
            (fun j : Fin len => maskBit (m % 2 ^ len) j.1) := funext hbit_eq
        rw [hfun]; exact hlow.2.2 (m % 2 ^ len) hm_lt
      rw [hlow_eq]
      have hmd := Nat.mod_add_div m (2 ^ len)
      change m % 2 ^ len + (if maskBit m (Fin.last len).1 = true then 2 ^ len else 0) = m
      rw [Fin.val_last]
      unfold maskBit
      match hq : m / 2 ^ len with
      | 0 => simp [hq] at hmd ⊢; omega
      | 1 => simp [hq] at hmd ⊢; omega
      | k + 2 => omega

/-- Reconstruct the full answer vector for `qs` from a short-query bitmask `zMask` and a
long-query bitmask `uMask`. -/
def combineQueryAnswers (m : ℕ) (qs : List Word) (zMask uMask : ℕ) : List Bool :=
  let qs_s := shortQueries m qs
  let qs_l := longQueries m qs
  qs.map fun y =>
    if y.length ≤ m then maskBit zMask (qs_s.idxOf y)
    else maskBit uMask (qs_l.idxOf y)

/-- Length and oracle exactness of `combineQueryAnswers`. -/
theorem combineQueryAnswers_map (m : ℕ) (qs : List Word) (H : Oracle) :
    let qs_s := shortQueries m qs
    let qs_l := longQueries m qs
    let zMask := maskOfBits qs_s.length (fun j => H qs_s[j.1])
    let uMask := maskOfBits qs_l.length (fun j => H qs_l[j.1])
    combineQueryAnswers m qs zMask uMask = qs.map H := by
  intro qs_s qs_l zMask uMask
  unfold combineQueryAnswers
  dsimp only
  apply List.map_congr_left
  intro y hy
  have hspec := shortLongQueries_spec m qs
  by_cases hle : y.length ≤ m
  · simp only [hle, ↓reduceIte]
    have hmem : y ∈ qs_s := (hspec.2.2.1 y).mpr ⟨hy, hle⟩
    have hlt : qs_s.idxOf y < qs_s.length := List.idxOf_lt_length_of_mem hmem
    have hbit := (maskOfBits_spec qs_s.length (fun j => H qs_s[j.1])).2.1 ⟨qs_s.idxOf y, hlt⟩
    simpa [List.getElem_idxOf] using hbit
  · simp only [hle, ↓reduceIte]
    have hmem : y ∈ qs_l := (hspec.2.2.2.2.2 y).mpr ⟨hy, by omega⟩
    have hlt : qs_l.idxOf y < qs_l.length := List.idxOf_lt_length_of_mem hmem
    have hbit := (maskOfBits_spec qs_l.length (fun j => H qs_l[j.1])).2.1 ⟨qs_l.idxOf y, hlt⟩
    simpa [List.getElem_idxOf] using hbit

/-- Exact counting inequality for short-query bucket pigeonhole: when `6 * (q + 1) ≤ n`,
there are strictly fewer than `2 ^ n` short-query profiles times `q`. -/
theorem shortLen_pigeonhole_bound {q m n : ℕ} (h6 : 6 * (q + 1) ≤ n)
    (hm : m = n / (4 * (q + 1))) :
    (2 ^ (m + 1) + 1) ^ q * q < 2 ^ n := by
  have h2m : 2 ^ (m + 1) + 1 ≤ 2 ^ (m + 2) := by
    rw [pow_succ 2 (m + 1)]; have : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow; omega
  have hpow : (2 ^ (m + 1) + 1) ^ q ≤ 2 ^ ((m + 2) * q) := by
    calc (2 ^ (m + 1) + 1) ^ q ≤ (2 ^ (m + 2)) ^ q := Nat.pow_le_pow_left h2m q
      _ = 2 ^ ((m + 2) * q) := (pow_mul 2 (m + 2) q).symm
  have hq_lt : q < 2 ^ q := Nat.lt_two_pow_self
  have hmq : 4 * (m * q) ≤ n := by
    have hdiv : 4 * (q + 1) * m ≤ n := by rw [hm]; exact Nat.mul_div_le n (4 * (q + 1))
    have : 4 * (m * q) ≤ 4 * (q + 1) * m := by nlinarith
    exact le_trans this hdiv
  have hexp : (m + 2) * q + q ≤ n := by
    have hmq_le : m * q ≤ n / 4 := by omega
    have h3q : 3 * q ≤ n / 2 := by omega
    have : (m + 2) * q + q = m * q + 3 * q := by ring
    omega
  calc (2 ^ (m + 1) + 1) ^ q * q
      < 2 ^ ((m + 2) * q) * 2 ^ q := by
        rcases eq_or_ne q 0 with rfl | hne
        · simp
        · exact Nat.mul_lt_mul_of_le_of_lt hpow hq_lt (Nat.two_pow_pos _)
    _ = 2 ^ ((m + 2) * q + q) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hexp

/-- Canonical deterministic bucket finder: scans `i < 2 ^ n` for the first length-`n` word
`x_i = natToWord (2 ^ n - 1 + i)` whose `shortQueries m (Q x_i)` matches at least `q + 1`
length-`n` words, returning the first `q + 1` matching words. -/
def findBucket (Q : Word → List Word) (m q n : ℕ) : List Word :=
  let allN := (List.range (2 ^ n)).map (fun i => natToWord (2 ^ n - 1 + i))
  let matchesOf (w : Word) : List Word :=
    (allN.filter (fun y => decide (shortQueries m (Q y) = shortQueries m (Q w)))).take (q + 1)
  match allN.find? (fun w => decide ((matchesOf w).length = q + 1)) with
  | some w => matchesOf w
  | none => []

/-- Length-`n` enumeration bijection: `i ↦ natToWord (2 ^ n - 1 + i)` maps `Fin (2 ^ n)`
bijectively onto all words of length `n`. -/
theorem natToWord_len_n (n i : ℕ) (hi : i < 2 ^ n) :
    (natToWord (2 ^ n - 1 + i)).length = n := by
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  set w := natToWord (2 ^ n - 1 + i)
  have hwn : wordToNat w = 2 ^ n - 1 + i := wordToNat_natToWord _
  have hb := wordToNat_bounds w
  rw [hwn] at hb
  have hlt1 : w.length < n + 1 := by
    by_contra hge
    push Not at hge
    have hp : 2 ^ (n + 1) ≤ 2 ^ w.length := Nat.pow_le_pow_right (by omega) hge
    rw [pow_succ] at hp; omega
  have hge1 : n ≤ w.length := by
    by_contra hlt
    push Not at hlt
    have hp : 2 ^ (w.length + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  omega

/-- **Short-Query Bucket Pigeonhole (`bvm99_short_query_bucket_pigeonhole`):**
Whenever `6 * (q + 1) ≤ n`, `m = n / (4 * (q + 1))`, and every length-`n` word issues `≤ q`
queries under `Q`, `findBucket Q m q n` returns `q + 1` distinct length-`n` words sharing the
exact same deduplicated short-query list (`|y| ≤ m`, length `≤ q`). -/
theorem bvm99_short_query_bucket_pigeonhole {Q : Word → List Word} {m q n : ℕ}
    (h6 : 6 * (q + 1) ≤ n) (hm : m = n / (4 * (q + 1)))
    (hQ : ∀ x : Word, x.length = n → (Q x).length ≤ q) :
    let B := findBucket Q m q n
    B.length = q + 1 ∧ B.Nodup ∧
    (∀ x ∈ B, x.length = n) ∧
    (∀ x ∈ B, ∀ y ∈ B, shortQueries m (Q x) = shortQueries m (Q y)) := by
  let allN : List Word := (List.range (2 ^ n)).map (fun i => natToWord (2 ^ n - 1 + i))
  have hall_len : allN.length = 2 ^ n := by simp [allN]
  have hall_nd : allN.Nodup := by
    refine List.Nodup.map (fun i j hij => ?_) List.nodup_range
    have := natToWord_injective hij; omega
  have hall_wlen : ∀ w ∈ allN, w.length = n := by
    intro w hw; simp only [allN, List.mem_map, List.mem_range] at hw
    rcases hw with ⟨i, hi, rfl⟩; exact natToWord_len_n n i hi
  let U := 2 ^ (m + 1)
  -- Encode any list of length ≤ q over `< U` as a function `Fin q → Fin (U + 1)`.
  let key (w : Word) : Fin q → Fin (U + 1) := fun j =>
    let ys := shortQueries m (Q w)
    if hj : j.1 < ys.length then
      if hlt : wordToNat ys[j.1] < U then ⟨wordToNat ys[j.1], by omega⟩ else ⟨U, by omega⟩
    else ⟨U, by omega⟩
  have hkey_inj : ∀ w₁ ∈ allN, ∀ w₂ ∈ allN, key w₁ = key w₂ →
      shortQueries m (Q w₁) = shortQueries m (Q w₂) := by
    intro w₁ hw₁ w₂ hw₂ heq
    set s₁ := shortQueries m (Q w₁)
    set s₂ := shortQueries m (Q w₂)
    have hsp1 := shortLongQueries_spec m (Q w₁)
    have hsp2 := shortLongQueries_spec m (Q w₂)
    have hl1 : s₁.length ≤ q := le_trans hsp1.2.1 (hQ w₁ (hall_wlen w₁ hw₁))
    have hl2 : s₂.length ≤ q := le_trans hsp2.2.1 (hQ w₂ (hall_wlen w₂ hw₂))
    have hltU : ∀ (w : Word) (y : Word), y ∈ shortQueries m (Q w) → wordToNat y < U := by
      intro w y hy
      have hyl : y.length ≤ m := ((shortLongQueries_spec m (Q w)).2.2.1 y).mp hy |>.2
      have hb := (wordToNat_bounds y).2
      have hp : 2 ^ (y.length + 1) ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      dsimp only [U]; omega
    have hlen_eq : s₁.length = s₂.length := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hval := congrArg (fun f => (f ⟨s₁.length, by omega⟩).1) heq
        have h1 : (key w₁ ⟨s₁.length, by omega⟩).1 = U := by
          simp [key, s₁]
        have h2 : (key w₂ ⟨s₁.length, by omega⟩).1 < U := by
          have hmem : s₂[s₁.length] ∈ s₂ := List.getElem_mem hlt
          have hu := hltU w₂ s₂[s₁.length] hmem
          simp [key, s₂, hlt, hu]
        omega
      · have hval := congrArg (fun f => (f ⟨s₂.length, by omega⟩).1) heq
        have h2 : (key w₂ ⟨s₂.length, by omega⟩).1 = U := by
          simp [key, s₂]
        have h1 : (key w₁ ⟨s₂.length, by omega⟩).1 < U := by
          have hmem : s₁[s₂.length] ∈ s₁ := List.getElem_mem hgt
          have hu := hltU w₁ s₁[s₂.length] hmem
          simp [key, s₁, hgt, hu]
        omega
    refine List.ext_getElem hlen_eq fun j hj1 hj2 => ?_
    have hval := congrArg (fun f => (f ⟨j, by omega⟩).1) heq
    have hu1 := hltU w₁ s₁[j] (List.getElem_mem hj1)
    have hu2 := hltU w₂ s₂[j] (List.getElem_mem hj2)
    have hwn : wordToNat s₁[j] = wordToNat s₂[j] := by
      simpa [key, s₁, s₂, hj1, hj2, hu1, hu2] using hval
    exact wordToNat_injective hwn
  -- Pigeonhole over `Fin (2 ^ n) → (Fin q → Fin (U + 1))`.
  have hex_large : ∃ w ∈ allN,
      q + 1 ≤ (allN.filter (fun y => decide (shortQueries m (Q y) = shortQueries m (Q w)))).length := by
    let f : Fin (2 ^ n) → (Fin q → Fin (U + 1)) := fun i => key (natToWord (2 ^ n - 1 + i.1))
    by_contra hall_small
    push Not at hall_small
    have hfiber : ∀ k : Fin q → Fin (U + 1),
        (Finset.univ.filter (fun i : Fin (2 ^ n) => f i = k)).card ≤ q := by
      intro k
      by_cases hne : (Finset.univ.filter (fun i : Fin (2 ^ n) => f i = k)).Nonempty
      · rcases hne with ⟨i₀, hi₀⟩
        have hfk : f i₀ = k := (Finset.mem_filter.mp hi₀).2
        set w₀ := natToWord (2 ^ n - 1 + i₀.1)
        have hw₀ : w₀ ∈ allN := by
          simp only [allN, List.mem_map, List.mem_range]; exact ⟨i₀.1, i₀.2, rfl⟩
        have hsmall := hall_small w₀ hw₀
        have hsub : (Finset.univ.filter (fun i : Fin (2 ^ n) => f i = k)).card ≤
            (allN.filter (fun y => decide (shortQueries m (Q y) = shortQueries m (Q w₀)))).length := by
          let emb : Fin (2 ^ n) ↪ Word :=
            ⟨fun i => natToWord (2 ^ n - 1 + i.1), fun a b hab => by
              have := natToWord_injective hab; exact Fin.ext (by omega)⟩
          have hcard : (Finset.univ.filter (fun i : Fin (2 ^ n) => f i = k)).card =
              ((Finset.univ.filter (fun i : Fin (2 ^ n) => f i = k)).map emb).card :=
            (Finset.card_map emb).symm
          rw [hcard]
          have hnd_filt : (allN.filter (fun y =>
              decide (shortQueries m (Q y) = shortQueries m (Q w₀)))).Nodup :=
            hall_nd.filter _
          rw [← List.toFinset_card_of_nodup hnd_filt]
          refine Finset.card_le_card fun y hy => ?_
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, emb] at hy
          rcases hy with ⟨i, hfi, rfl⟩
          have hy_mem : natToWord (2 ^ n - 1 + i.1) ∈ allN := by
            simp only [allN, List.mem_map, List.mem_range]; exact ⟨i.1, i.2, rfl⟩
          rw [List.mem_toFinset, List.mem_filter]
          exact ⟨hy_mem, decide_eq_true (hkey_inj _ hy_mem w₀ hw₀ (hfi.trans hfk.symm))⟩
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
    have hsum : 2 ^ n = ∑ k : Fin q → Fin (U + 1),
        (Finset.univ.filter (fun i : Fin (2 ^ n) => f i = k)).card := by
      have := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)
      simpa using this
    have hsum_le : ∑ k : Fin q → Fin (U + 1),
        (Finset.univ.filter (fun i : Fin (2 ^ n) => f i = k)).card ≤
        (U + 1) ^ q * q := by
      calc ∑ k : Fin q → Fin (U + 1),
            (Finset.univ.filter (fun i : Fin (2 ^ n) => f i = k)).card
          ≤ ∑ _k : Fin q → Fin (U + 1), q := Finset.sum_le_sum fun k _ => hfiber k
        _ = Fintype.card (Fin q → Fin (U + 1)) * q := by simp
        _ = (U + 1) ^ q * q := by simp [Fintype.card_pi]
    have hpig := shortLen_pigeonhole_bound h6 hm
    have hle_n : 2 ^ n ≤ (2 ^ (m + 1) + 1) ^ q * q := hsum ▸ hsum_le
    omega
  -- Now extract `findBucket`'s exact properties.
  rcases hex_large with ⟨w_wit, hw_wit, hlen_wit⟩
  unfold findBucket
  dsimp only
  let matchesOf (w : Word) : List Word :=
    (allN.filter (fun y => decide (shortQueries m (Q y) = shortQueries m (Q w)))).take (q + 1)
  have hsome : ∃ w, allN.find? (fun w => decide ((matchesOf w).length = q + 1)) = some w := by
    rcases Option.eq_none_or_eq_some
      (allN.find? (fun w => decide ((matchesOf w).length = q + 1))) with hnone | ⟨w, hw⟩
    · exfalso
      have hbad := List.find?_eq_none.mp hnone w_wit hw_wit
      have hml : (matchesOf w_wit).length = q + 1 := by
        simp only [matchesOf, List.length_take]; omega
      exact hbad (decide_eq_true hml)
    · exact ⟨w, hw⟩
  rcases hsome with ⟨w, hw⟩
  change let B := match allN.find? (fun w => decide ((matchesOf w).length = q + 1)) with
      | some w => matchesOf w | none => []
    _
  rw [hw]
  dsimp only
  have hpred : (matchesOf w).length = q + 1 :=
    of_decide_eq_true (List.find?_some (p := fun w => decide ((matchesOf w).length = q + 1)) hw)
  have hsub : ∀ x ∈ matchesOf w, x ∈ allN.filter
      (fun y => decide (shortQueries m (Q y) = shortQueries m (Q w))) :=
    fun x hx => List.mem_of_mem_take hx
  refine ⟨hpred, (hall_nd.filter _).take, fun x hx => hall_wlen x (List.mem_filter.mp (hsub x hx)).1,
    fun x hx y hy => ?_⟩
  have hx' := of_decide_eq_true (List.mem_filter.mp (hsub x hx)).2
  have hy' := of_decide_eq_true (List.mem_filter.mp (hsub y hy)).2
  exact hx'.trans hy'.symm

/-- Conditional majority bit of `E x (combineQueryAnswers m (Q x) zMask uMask)` over all
long-query assignments `uMask < 2 ^ |longQueries m (Q x)|`: returns `true` iff strictly more
than half of long-query assignments evaluate to `true`. -/
def majBit (Q : Word → List Word) (E : Word → List Bool → Bool) (m : ℕ) (x : Word)
    (zMask : ℕ) : Bool :=
  let ql := (longQueries m (Q x)).length
  let cnt := ((List.range (2 ^ ql)).filter
    (fun uMask => E x (combineQueryAnswers m (Q x) zMask uMask))).length
  decide (2 ^ ql < 2 * cnt)

/-- The opposite of `majBit` is always a minority event (`2 * count ≤ 2 ^ |qs_l|`). -/
theorem majBit_opposite_minority (Q : Word → List Word) (E : Word → List Bool → Bool)
    (m : ℕ) (x : Word) (zMask : ℕ) (b : Bool) (hne : b ≠ majBit Q E m x zMask) :
    let qs_l := longQueries m (Q x)
    2 * (Finset.univ.filter fun u : Fin qs_l.length → Bool =>
      (E x (combineQueryAnswers m (Q x) zMask (maskOfBits qs_l.length u)) == b) = true).card ≤
      2 ^ qs_l.length := by
  intro qs_l
  set ql := qs_l.length
  let P : (Fin ql → Bool) → Bool := fun u =>
    E x (combineQueryAnswers m (Q x) zMask (maskOfBits ql u))
  have hbij : ∀ target : Bool,
      (Finset.univ.filter fun u : Fin ql → Bool => P u = target).card =
      ((List.range (2 ^ ql)).filter (fun uMask =>
        decide (E x (combineQueryAnswers m (Q x) zMask uMask) = target))).length := by
    intro target
    let emb : (Fin ql → Bool) ↪ ℕ :=
      ⟨maskOfBits ql, fun u₁ u₂ heq => funext fun j => by
        have h1 := (maskOfBits_spec ql u₁).2.1 j
        have h2 := (maskOfBits_spec ql u₂).2.1 j
        rw [← h1, heq, h2]⟩
    rw [← Finset.card_map emb]
    have hnd : ((List.range (2 ^ ql)).filter (fun uMask =>
        decide (E x (combineQueryAnswers m (Q x) zMask uMask) = target))).Nodup :=
      List.nodup_range.filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1; ext uMask
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, emb,
      List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨(maskOfBits_spec ql u).1, hu⟩
    · rintro ⟨hlt, hE⟩
      refine ⟨fun j => maskBit uMask j.1, ?_, (maskOfBits_spec ql (fun _ => false)).2.2 uMask hlt⟩
      simp only [P]
      rw [(maskOfBits_spec ql (fun _ => false)).2.2 uMask hlt]
      exact hE
  have htot : (Finset.univ.filter fun u : Fin ql → Bool => P u = true).card +
      (Finset.univ.filter fun u : Fin ql → Bool => P u = false).card = 2 ^ ql := by
    have hdisj : Disjoint (Finset.univ.filter fun u : Fin ql → Bool => P u = true)
        (Finset.univ.filter fun u : Fin ql → Bool => P u = false) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h0 => by rw [h1] at h0; cases h0
    rw [← Finset.card_union_of_disjoint hdisj]
    have hun : (Finset.univ.filter fun u : Fin ql → Bool => P u = true) ∪
        (Finset.univ.filter fun u : Fin ql → Bool => P u = false) = Finset.univ := by
      ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases P u <;> simp
    rw [hun, Finset.card_univ, Fintype.card_pi]
    simp
  have hcntT : (Finset.univ.filter fun u : Fin ql → Bool => P u = true).card =
      ((List.range (2 ^ ql)).filter (fun uMask =>
        E x (combineQueryAnswers m (Q x) zMask uMask))).length := by
    simpa using hbij true
  have hmb : majBit Q E m x zMask = decide (2 ^ ql < 2 *
      (Finset.univ.filter fun u : Fin ql → Bool => P u = true).card) := by
    unfold majBit; dsimp only [ql, qs_l]; rw [← hcntT]
  have hbeq : (Finset.univ.filter fun u : Fin ql → Bool => (P u == b) = true) =
      (Finset.univ.filter fun u : Fin ql → Bool => P u = b) := by
    ext u; simp
  change 2 * (Finset.univ.filter fun u : Fin ql → Bool => (P u == b) = true).card ≤ 2 ^ ql
  rw [hbeq]
  rw [hmb] at hne
  cases hb : b
  · subst hb
    have hgt : 2 ^ ql < 2 * (Finset.univ.filter fun u : Fin ql → Bool => P u = true).card := by
      by_contra hle; simp [hle] at hne
    omega
  · subst hb
    have hle : ¬(2 ^ ql < 2 * (Finset.univ.filter fun u : Fin ql → Bool => P u = true).card) := by
      intro hgt; simp [hgt] at hne
    omega

/-- Test whether a bitmask `aMask` agrees with the conditional majority vector
`i ↦ majBit Q E m bucket[i] zMask` for some short-query assignment `zMask < 2 ^ zLen`. -/
def inMajRange (Q : Word → List Word) (E : Word → List Bool → Bool) (m : ℕ)
    (bucket : List Word) (zLen aMask : ℕ) : Bool :=
  (List.range (2 ^ zLen)).any fun zMask =>
    (List.range bucket.length).all fun i =>
      maskBit aMask i == majBit Q E m (bucket.getD i []) zMask

/-- Lexicographically first target bitmask `aMask < 2 ^ bucket.length` outside `inMajRange`. -/
def findTargetMask (Q : Word → List Word) (E : Word → List Bool → Bool) (m : ℕ)
    (bucket : List Word) (zLen : ℕ) : ℕ :=
  ((List.range (2 ^ bucket.length)).find? fun aMask =>
    !inMajRange Q E m bucket zLen aMask).getD 0

/-- **Majority Diagonalization Lemma (`bvm99_majority_diagonalization_lemma`):**
Whenever `zLen < bucket.length`, `inMajRange` covers at most `2 ^ zLen` of the `2 ^ bucket.length`
bitmasks (strictly a minority: `2 * |inMajRange| ≤ 2 ^ bucket.length`), and `findTargetMask`
returns a bitmask `< 2 ^ bucket.length` disagreeing with `majBit` at some bucket element for
every short-query assignment `zMask < 2 ^ zLen`. -/
theorem bvm99_majority_diagonalization_lemma (Q : Word → List Word)
    (E : Word → List Bool → Bool) (m : ℕ) (bucket : List Word) (zLen : ℕ)
    (hz : zLen < bucket.length) :
    2 * (Finset.univ.filter fun a : Fin bucket.length → Bool =>
      inMajRange Q E m bucket zLen (maskOfBits bucket.length a) = true).card ≤ 2 ^ bucket.length ∧
    findTargetMask Q E m bucket zLen < 2 ^ bucket.length ∧
    inMajRange Q E m bucket zLen (findTargetMask Q E m bucket zLen) = false := by
  let majVec : Fin (2 ^ zLen) → (Fin bucket.length → Bool) := fun z i =>
    majBit Q E m (bucket.getD i.1 []) z.1
  have hsub : (Finset.univ.filter fun a : Fin bucket.length → Bool =>
      inMajRange Q E m bucket zLen (maskOfBits bucket.length a) = true) ⊆
      Finset.univ.image majVec := by
    intro a ha
    have hin := (Finset.mem_filter.mp ha).2
    unfold inMajRange at hin
    rw [List.any_eq_true] at hin
    rcases hin with ⟨zMask, hzmem, hall⟩
    rw [List.mem_range] at hzmem
    rw [List.all_eq_true] at hall
    refine Finset.mem_image.mpr ⟨⟨zMask, hzmem⟩, Finset.mem_univ _, funext fun i => ?_⟩
    have hi := hall i.1 (List.mem_range.mpr i.2)
    have hbit := (maskOfBits_spec bucket.length a).2.1 i
    simp only [beq_iff_eq, hbit] at hi
    exact hi.symm
  have hcard : (Finset.univ.filter fun a : Fin bucket.length → Bool =>
      inMajRange Q E m bucket zLen (maskOfBits bucket.length a) = true).card ≤ 2 ^ zLen := by
    calc _ ≤ (Finset.univ.image majVec).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin (2 ^ zLen))).card := Finset.card_image_le
      _ = 2 ^ zLen := by simp
  have hmin : 2 * (Finset.univ.filter fun a : Fin bucket.length → Bool =>
      inMajRange Q E m bucket zLen (maskOfBits bucket.length a) = true).card ≤ 2 ^ bucket.length := by
    calc 2 * _ ≤ 2 * 2 ^ zLen := Nat.mul_le_mul_left 2 hcard
      _ = 2 ^ (zLen + 1) := by rw [pow_succ']
      _ ≤ 2 ^ bucket.length := Nat.pow_le_pow_right (by omega) hz
  have hex : ∃ aMask ∈ List.range (2 ^ bucket.length),
      (!inMajRange Q E m bucket zLen aMask) = true := by
    by_contra hnone
    push Not at hnone
    have hall : (Finset.univ.filter fun a : Fin bucket.length → Bool =>
        inMajRange Q E m bucket zLen (maskOfBits bucket.length a) = true) = Finset.univ := by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hbad := hnone (maskOfBits bucket.length a)
        (List.mem_range.mpr (maskOfBits_spec bucket.length a).1)
      cases hval : inMajRange Q E m bucket zLen (maskOfBits bucket.length a)
      · simp [hval] at hbad
      · rfl
    rw [hall, Finset.card_univ, Fintype.card_pi] at hmin
    simp only [Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hmin
    have hpos : 0 < 2 ^ bucket.length := Nat.two_pow_pos _
    omega
  rcases hex with ⟨a0, ha0_mem, ha0_ok⟩
  have hfind : ∃ aMask, ((List.range (2 ^ bucket.length)).find? fun a =>
      !inMajRange Q E m bucket zLen a) = some aMask := by
    rcases Option.eq_none_or_eq_some ((List.range (2 ^ bucket.length)).find? fun a =>
      !inMajRange Q E m bucket zLen a) with hnone | ⟨a, ha⟩
    · exact absurd ha0_ok (List.find?_eq_none.mp hnone a0 ha0_mem)
    · exact ⟨a, ha⟩
  rcases hfind with ⟨aMask, hsome⟩
  have hmem := List.mem_of_find?_eq_some hsome
  have hok := List.find?_some hsome
  refine ⟨hmin, ?_, ?_⟩
  · unfold findTargetMask; rw [hsome]; exact List.mem_range.mp hmem
  · unfold findTargetMask; rw [hsome]; simpa using hok

/-! ## Section 3: Fuel Determinism, Lutz Measure Conservation, and `P`/`NP`/`E`/`EXP` Bounds -/

/-- General `RunsIn` rule for `.ite` allowing any `Val` condition `vc` (branching on `vc.toBool`). -/
theorem runsIn_ite_val {H : Oracle} {env : List Val} {c t e : WordProg} {vc vt ve : Val}
    {cc ct ce : ℕ} (hc : RunsIn H c env vc cc)
    (ht : vc.toBool = true → RunsIn H t env vt ct)
    (he : vc.toBool = false → RunsIn H e env ve ce) :
    RunsIn H (.ite c t e) env (if vc.toBool then vt else ve) (cc + max ct ce + 1) := by
  intro fuel hfuel
  cases fuel with
  | zero => omega
  | succ fl =>
    obtain ⟨⟨⟨vc', rem1⟩, hle1⟩, hr1, hvc, hrem1⟩ := hc fl (by omega)
    dsimp only at hvc hrem1 hle1; subst hvc
    cases hb : vc'.toBool with
    | true =>
      obtain ⟨⟨⟨v, rem2⟩, hle2⟩, hr2, hv, hrem2⟩ := ht hb rem1 (by omega)
      dsimp only at hv hrem2 hle2
      simp only [evalProgAux, hr1, hb, ↓reduceIte, hr2]
      exact ⟨_, rfl, hv, by dsimp only; omega⟩
    | false =>
      obtain ⟨⟨⟨v, rem2⟩, hle2⟩, hr2, hv, hrem2⟩ := he hb rem1 (by omega)
      dsimp only at hv hrem2 hle2
      simp only [evalProgAux, hr1, hb, Bool.false_eq_true, ↓reduceIte, hr2]
      exact ⟨_, rfl, hv, by dsimp only; omega⟩

/-- `Val.toBool` of `evalBinOp .boolEq v v` is `true` iff `v` is a `.bool`. -/
theorem evalBinOp_boolEq_self_toBool (v : Val) :
    (evalBinOp .boolEq v v).toBool = match v with | .bool _ => true | _ => false := by
  cases v <;> simp [evalBinOp, Val.toBool]

/-- `Val.toBool` of `evalBinOp .wordEq v v` is `true` iff `v` is a `.word`. -/
theorem evalBinOp_wordEq_self_toBool (v : Val) :
    (evalBinOp .wordEq v v).toBool = match v with | .word _ => true | _ => false := by
  cases v <;> simp [evalBinOp, Val.toBool]

/-- Fuel monotonicity for `evalProgAux` and `evalFoldAux`: extra fuel preserves the output value
and adds exact slack to the remaining fuel. -/
theorem evalProgAux_fuel_mono (H : Oracle) :
    ∀ (f₁ : ℕ),
      (∀ (f₂ : ℕ) (env : List Val) (p : WordProg) (v : Val) (r₁ : ℕ) (h₁ : r₁ ≤ f₁)
        (hle : f₁ ≤ f₂), evalProgAux H f₁ env p = some ⟨(v, r₁), h₁⟩ →
        evalProgAux H f₂ env p = some ⟨(v, r₁ + (f₂ - f₁)), by omega⟩) ∧
      (∀ (f₂ : ℕ) (env : List Val) (body : WordProg) (idx remIter : ℕ) (acc v : Val)
        (r₁ : ℕ) (h₁ : r₁ ≤ f₁) (hle : f₁ ≤ f₂),
        evalFoldAux H f₁ env body idx remIter acc = some ⟨(v, r₁), h₁⟩ →
        evalFoldAux H f₂ env body idx remIter acc = some ⟨(v, r₁ + (f₂ - f₁)), by omega⟩) := by
  intro f₁
  induction f₁ using Nat.strong_induction_on with
  | _ f₁ ih =>
    have hch : ∀ (w v : Val) (a b r : ℕ) (h : r ≤ a) (hab : a ≤ b),
        chargeVal w a = some ⟨(v, r), h⟩ →
        chargeVal w b = some ⟨(v, r + (b - a)), by omega⟩ := by
      intro w v a b r h hab hc
      unfold chargeVal at hc ⊢
      split_ifs at hc with hle
      · simp only [Option.some.injEq, Subtype.mk.injEq, Prod.mk.injEq] at hc
        rcases hc with ⟨rfl, rfl⟩
        have hle' : valSize w ≤ b := by omega
        simp only [hle', ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq, Prod.mk.injEq, true_and]
        omega
    have hleaf : ∀ (w v : Val) (fl fl₂ r₁ : ℕ) (h₁ : r₁ ≤ fl + 1) (hfl : fl ≤ fl₂),
        ((chargeVal w fl).map fun ⟨r, hr⟩ => (⟨r, by omega⟩ : {r : Val × ℕ // r.2 ≤ fl + 1})) =
          some ⟨(v, r₁), h₁⟩ →
        ((chargeVal w fl₂).map fun ⟨r, hr⟩ => (⟨r, by omega⟩ : {r : Val × ℕ // r.2 ≤ fl₂ + 1})) =
          some ⟨(v, r₁ + (fl₂ + 1 - (fl + 1))), by omega⟩ := by
      intro w v fl fl₂ r₁ h₁ hfl hev
      rw [Option.map_eq_some_iff] at hev ⊢
      rcases hev with ⟨⟨⟨v', r'⟩, hr'⟩, hc, heq⟩
      simp only [Subtype.mk.injEq, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      refine ⟨⟨(v', r' + (fl₂ - fl)), by omega⟩, hch w v' fl fl₂ r' hr' hfl hc, ?_⟩
      simp only [Subtype.mk.injEq, Prod.mk.injEq, true_and]; omega
    constructor
    · intro f₂ env p v r₁ h₁ hle hev
      cases f₁ with
      | zero => simp [evalProgAux] at hev
      | succ fl =>
        obtain ⟨fl₂, rfl⟩ : ∃ fl₂, f₂ = fl₂ + 1 := ⟨f₂ - 1, by omega⟩
        have hfl : fl ≤ fl₂ := by omega
        cases p with
        | var i => simp only [evalProgAux] at hev ⊢; exact hleaf _ _ _ _ _ _ hfl hev
        | constNat n => simp only [evalProgAux] at hev ⊢; exact hleaf _ _ _ _ _ _ hfl hev
        | constBool b => simp only [evalProgAux] at hev ⊢; exact hleaf _ _ _ _ _ _ hfl hev
        | nilWord => simp only [evalProgAux] at hev ⊢; exact hleaf _ _ _ _ _ _ hfl hev
        | nilList => simp only [evalProgAux] at hev ⊢; exact hleaf _ _ _ _ _ _ hfl hev
        | unop op a =>
          simp only [evalProgAux] at hev ⊢
          cases ha : evalProgAux H fl env a with
          | none => simp [ha] at hev
          | some ra =>
            rcases ra with ⟨⟨va, rem1⟩, hrem1⟩
            simp only [ha] at hev
            have ha' := (ih fl (by omega)).1 fl₂ env a va rem1 hrem1 hfl ha
            simp only [ha']
            rw [Option.map_eq_some_iff] at hev ⊢
            rcases hev with ⟨⟨⟨v', r'⟩, hr'⟩, hc, heq⟩
            simp only [Subtype.mk.injEq, Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
            have hc' := hch _ _ rem1 (rem1 + (fl₂ - fl)) r' hr' (by omega) hc
            refine ⟨⟨(v', r' + (fl₂ - fl)), by omega⟩, by simpa [Nat.add_sub_cancel_left] using hc', ?_⟩
            simp only [Subtype.mk.injEq, Prod.mk.injEq, true_and]; omega
        | binop op a b =>
          simp only [evalProgAux] at hev ⊢
          cases ha : evalProgAux H fl env a with
          | none => simp [ha] at hev
          | some ra =>
            rcases ra with ⟨⟨va, rem1⟩, hrem1⟩; simp only [ha] at hev
            cases hb : evalProgAux H rem1 env b with
            | none => simp [hb] at hev
            | some rb =>
              rcases rb with ⟨⟨vb, rem2⟩, hrem2⟩; simp only [hb] at hev
              have ha' := (ih fl (by omega)).1 fl₂ env a va rem1 hrem1 hfl ha
              have hb' := (ih rem1 (by omega)).1 (rem1 + (fl₂ - fl)) env b vb rem2 hrem2 (by omega) hb
              simp only [Nat.add_sub_cancel_left] at hb'
              simp only [ha', hb']
              rw [Option.map_eq_some_iff] at hev ⊢
              rcases hev with ⟨⟨⟨v', r'⟩, hr'⟩, hc, heq⟩
              simp only [Subtype.mk.injEq, Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
              have hc' := hch _ _ rem2 (rem2 + (fl₂ - fl)) r' hr' (by omega) hc
              refine ⟨⟨(v', r' + (fl₂ - fl)), by omega⟩, by simpa [Nat.add_sub_cancel_left] using hc', ?_⟩
              simp only [Subtype.mk.injEq, Prod.mk.injEq, true_and]; omega
        | ite c t e =>
          simp only [evalProgAux] at hev ⊢
          cases hc : evalProgAux H fl env c with
          | none => simp [hc] at hev
          | some rc =>
            rcases rc with ⟨⟨vc, rem1⟩, hrem1⟩; simp only [hc] at hev
            cases hbr : evalProgAux H rem1 env (if vc.toBool then t else e) with
            | none => simp [hbr] at hev
            | some rbr =>
              rcases rbr with ⟨⟨v', r'⟩, hr'⟩
              simp only [hbr, Option.some.injEq, Subtype.mk.injEq, Prod.mk.injEq] at hev
              rcases hev with ⟨rfl, rfl⟩
              have hc' := (ih fl (by omega)).1 fl₂ env c vc rem1 hrem1 hfl hc
              have hbr' := (ih rem1 (by omega)).1 (rem1 + (fl₂ - fl)) env _ v' r' hr' (by omega) hbr
              simp only [Nat.add_sub_cancel_left] at hbr'
              simp only [hc', hbr', Option.some.injEq, Subtype.mk.injEq, Prod.mk.injEq, true_and]
              omega
        | letIn b body =>
          simp only [evalProgAux] at hev ⊢
          cases hb : evalProgAux H fl env b with
          | none => simp [hb] at hev
          | some rb =>
            rcases rb with ⟨⟨vb, rem1⟩, hrem1⟩; simp only [hb] at hev
            cases hbd : evalProgAux H rem1 (vb :: env) body with
            | none => simp [hbd] at hev
            | some rbd =>
              rcases rbd with ⟨⟨v', r'⟩, hr'⟩
              simp only [hbd, Option.some.injEq, Subtype.mk.injEq, Prod.mk.injEq] at hev
              rcases hev with ⟨rfl, rfl⟩
              have hb' := (ih fl (by omega)).1 fl₂ env b vb rem1 hrem1 hfl hb
              have hbd' := (ih rem1 (by omega)).1 (rem1 + (fl₂ - fl)) (vb :: env) body v' r' hr'
                (by omega) hbd
              simp only [Nat.add_sub_cancel_left] at hbd'
              simp only [hb', hbd', Option.some.injEq, Subtype.mk.injEq, Prod.mk.injEq, true_and]
              omega
        | foldNat count init body =>
          simp only [evalProgAux] at hev ⊢
          cases hc : evalProgAux H fl env count with
          | none => simp [hc] at hev
          | some rc =>
            rcases rc with ⟨⟨vc, rem1⟩, hrem1⟩; simp only [hc] at hev
            cases hi : evalProgAux H rem1 env init with
            | none => simp [hi] at hev
            | some ri =>
              rcases ri with ⟨⟨v0, rem2⟩, hrem2⟩; simp only [hi] at hev
              rw [Option.map_eq_some_iff] at hev
              rcases hev with ⟨⟨⟨v', r'⟩, hr'⟩, hfd, heq⟩
              simp only [Subtype.mk.injEq, Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
              have hc' := (ih fl (by omega)).1 fl₂ env count vc rem1 hrem1 hfl hc
              have hi' := (ih rem1 (by omega)).1 (rem1 + (fl₂ - fl)) env init v0 rem2 hrem2 (by omega) hi
              simp only [Nat.add_sub_cancel_left] at hi'
              have hfd' := (ih rem2 (by omega)).2 (rem2 + (fl₂ - fl)) env body 0 vc.toNat v0 v' r' hr'
                (by omega) hfd
              simp only [Nat.add_sub_cancel_left] at hfd'
              simp only [hc', hi', hfd', Option.map_some, Option.some.injEq, Subtype.mk.injEq,
                Prod.mk.injEq, true_and]
              omega
        | query arg =>
          simp only [evalProgAux] at hev ⊢
          cases ha : evalProgAux H fl env arg with
          | none => simp [ha] at hev
          | some ra =>
            rcases ra with ⟨⟨va, rem1⟩, hrem1⟩; simp only [ha] at hev
            have ha' := (ih fl (by omega)).1 fl₂ env arg va rem1 hrem1 hfl ha
            simp only [ha']
            rw [Option.map_eq_some_iff] at hev ⊢
            rcases hev with ⟨⟨⟨v', r'⟩, hr'⟩, hc, heq⟩
            simp only [Subtype.mk.injEq, Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
            have hc' := hch _ _ rem1 (rem1 + (fl₂ - fl)) r' hr' (by omega) hc
            refine ⟨⟨(v', r' + (fl₂ - fl)), by omega⟩, by simpa [Nat.add_sub_cancel_left] using hc', ?_⟩
            simp only [Subtype.mk.injEq, Prod.mk.injEq, true_and]; omega
        | simProg code fuelArg input =>
          simp only [evalProgAux] at hev ⊢
          cases hc : evalProgAux H fl env code with
          | none => simp [hc] at hev
          | some rc =>
            rcases rc with ⟨⟨vc, rem1⟩, hrem1⟩; simp only [hc] at hev
            cases hf : evalProgAux H rem1 env fuelArg with
            | none => simp [hf] at hev
            | some rf =>
              rcases rf with ⟨⟨vf, rem2⟩, hrem2⟩; simp only [hf] at hev
              cases hx : evalProgAux H rem2 env input with
              | none => simp [hx] at hev
              | some rx =>
                rcases rx with ⟨⟨vx, rem3⟩, hrem3⟩; simp only [hx] at hev
                split_ifs at hev with hfr
                · rw [Option.map_eq_some_iff] at hev
                  rcases hev with ⟨⟨⟨v', r'⟩, hr'⟩, hcm, heq⟩
                  simp only [Subtype.mk.injEq, Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
                  have hc' := (ih fl (by omega)).1 fl₂ env code vc rem1 hrem1 hfl hc
                  have hf' := (ih rem1 (by omega)).1 (rem1 + (fl₂ - fl)) env fuelArg vf rem2 hrem2
                    (by omega) hf
                  simp only [Nat.add_sub_cancel_left] at hf'
                  have hx' := (ih rem2 (by omega)).1 (rem2 + (fl₂ - fl)) env input vx rem3 hrem3
                    (by omega) hx
                  simp only [Nat.add_sub_cancel_left] at hx'
                  have hfr' : vf.toNat ≤ rem3 + (fl₂ - fl) := by omega
                  simp only [hc', hf', hx', hfr', ↓reduceDIte, Option.map_eq_some_iff]
                  have hcm' := hch _ _ (rem3 - vf.toNat) (rem3 + (fl₂ - fl) - vf.toNat) r' hr'
                    (by omega) hcm
                  refine ⟨⟨(v', r' + (fl₂ - fl)), by omega⟩, ?_, ?_⟩
                  · convert hcm' using 2
                    simp only [Subtype.mk.injEq, Prod.mk.injEq, true_and]; omega
                  · simp only [Subtype.mk.injEq, Prod.mk.injEq, true_and]; omega
    · intro f₂ env body idx remIter acc v r₁ h₁ hle hev
      cases remIter with
      | zero =>
        simp only [evalFoldAux, Option.some.injEq, Subtype.mk.injEq, Prod.mk.injEq] at hev ⊢
        rcases hev with ⟨rfl, rfl⟩; exact ⟨rfl, by omega⟩
      | succ rem =>
        cases f₁ with
        | zero => simp [evalFoldAux] at hev
        | succ fl =>
          obtain ⟨fl₂, rfl⟩ : ∃ fl₂, f₂ = fl₂ + 1 := ⟨f₂ - 1, by omega⟩
          simp only [evalFoldAux] at hev ⊢
          cases hb : evalProgAux H fl (.nat idx :: acc :: env) body with
          | none => simp [hb] at hev
          | some rb =>
            rcases rb with ⟨⟨acc', rem1⟩, hrem1⟩; simp only [hb] at hev
            rw [Option.map_eq_some_iff] at hev
            rcases hev with ⟨⟨⟨v', r'⟩, hr'⟩, hfd, heq⟩
            simp only [Subtype.mk.injEq, Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
            have hb' := (ih fl (by omega)).1 fl₂ (.nat idx :: acc :: env) body acc' rem1 hrem1
              (by omega) hb
            have hfd' := (ih rem1 (by omega)).2 (rem1 + (fl₂ - fl)) env body (idx + 1) rem acc'
              v' r' hr' (by omega) hfd
            simp only [Nat.add_sub_cancel_left] at hfd'
            simp only [hb', hfd', Option.map_some, Option.some.injEq, Subtype.mk.injEq,
              Prod.mk.injEq, true_and]
            omega

/-- Output uniqueness of `evalProgAux` across fuel budgets. -/
theorem evalProgAux_unique {H : Oracle} {f₁ f₂ : ℕ} {env : List Val} {p : WordProg}
    {v₁ v₂ : Val} {r₁ r₂ : ℕ} {h₁ : r₁ ≤ f₁} {h₂ : r₂ ≤ f₂}
    (he₁ : evalProgAux H f₁ env p = some ⟨(v₁, r₁), h₁⟩)
    (he₂ : evalProgAux H f₂ env p = some ⟨(v₂, r₂), h₂⟩) : v₁ = v₂ := by
  rcases le_total f₁ f₂ with hle | hle
  · have h := (evalProgAux_fuel_mono H f₁).1 f₂ env p v₁ r₁ h₁ hle he₁
    rw [he₂] at h; simp only [Option.some.injEq, Subtype.mk.injEq, Prod.mk.injEq] at h
    exact h.1.symm
  · have h := (evalProgAux_fuel_mono H f₂).1 f₁ env p v₂ r₂ h₂ hle he₂
    rw [he₁] at h; simp only [Option.some.injEq, Subtype.mk.injEq, Prod.mk.injEq] at h
    exact h.1

/-- Greedy martingale-avoidance prefix (`diagMartPrefix d m`). -/
def diagMartPrefix (d : RatMartingale) : ℕ → List Bool
  | 0 => []
  | m + 1 =>
      let w := diagMartPrefix d m
      w ++ [decide (d (w ++ [true]) ≤ d (w ++ [false]))]

/-- Diagonal language avoiding martingale `d`. -/
def diagMartLang (d : RatMartingale) : Lang :=
  fun x => (diagMartPrefix d (wordToNat x + 1)).getD (wordToNat x) false

/-- `diagMartLang d` matches `diagMartPrefix d` and forces `d (charPrefix (diagMartLang d) m) ≤ d []`. -/
theorem diagMartLang_fails {d : RatMartingale} (hd : IsMartingale d) :
    (∀ m, (diagMartPrefix d m).length = m ∧ charPrefix (diagMartLang d) m = diagMartPrefix d m) ∧
    ¬ Succeeds d (diagMartLang d) := by
  have hlen : ∀ m, (diagMartPrefix d m).length = m := by
    intro m; induction m with | zero => rfl | succ m ih => simp [diagMartPrefix, ih]
  have htake : ∀ m k, k ≤ m → (diagMartPrefix d m).take k = diagMartPrefix d k := by
    intro m; induction m with
    | zero => intro k hk; rw [Nat.eq_zero_of_le_zero hk]; rfl
    | succ m ih =>
      intro k hk
      rcases eq_or_lt_of_le hk with rfl | hlt
      · rw [List.take_of_length_le (by rw [hlen])]
      · simp only [diagMartPrefix]
        rw [List.take_append_of_le_length (by rw [hlen]; omega)]; exact ih k (by omega)
  have hchar : ∀ m, charPrefix (diagMartLang d) m = diagMartPrefix d m := by
    intro m
    refine List.ext_getElem (by rw [charPrefix_length, hlen]) fun j hj1 hj2 => ?_
    have hjm : j < m := by rw [charPrefix_length] at hj1; exact hj1
    have h1 : (charPrefix (diagMartLang d) m)[j] = diagMartLang d (natToWord j) := by
      simp [charPrefix]
    have h2 : (diagMartPrefix d m)[j] = (diagMartPrefix d m).getD j false := by
      simp [List.getD_eq_getElem?_getD, hj2]
    have ht := htake m (j + 1) hjm
    rw [h1, h2]
    unfold diagMartLang
    rw [wordToNat_natToWord, ← ht, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (by omega)]
  have hmono : ∀ m, d (diagMartPrefix d m) ≤ d [] := by
    intro m; induction m with
    | zero => exact le_refl _
    | succ m ih =>
      simp only [diagMartPrefix]
      have havg := hd.2 (diagMartPrefix d m)
      by_cases hle : d (diagMartPrefix d m ++ [true]) ≤ d (diagMartPrefix d m ++ [false])
      · simp only [hle, decide_true]; linarith
      · simp only [hle, decide_false]; linarith
  refine ⟨fun m => ⟨hlen m, hchar m⟩, fun hsucc => ?_⟩
  obtain ⟨m, hm⟩ := hsucc (d [] + 1); rw [hchar m] at hm; linarith [hmono m]

/-- Parameterized `WordProg` computing `diagMartLang d` given program `p` and fuel generator. -/
def diagMartProg (p : WordProg) (fuelGen : WordProg → WordProg) : WordProg :=
  let stepBody : WordProg :=
    let wF := .binop .wordAppend (.var 1) (.binop .wordCons (.constBool false) .nilWord)
    let wT := .binop .wordAppend (.var 1) (.binop .wordCons (.constBool true) .nilWord)
    let len1 := .unop .natSucc (.unop .wordLen (.var 1))
    .binop .wordAppend (.var 1)
      (.binop .wordCons (.binop .ratLe (callPureProg p (fuelGen len1) wT)
        (callPureProg p (fuelGen len1) wF)) .nilWord)
  .binop .wordGet (.unop .wordToNat (.var 0))
    (.foldNat (.unop .natSucc (.unop .wordToNat (.var 0))) .nilWord stepBody)

/-- Unified `RunsIn` bound for `diagMartProg`, shared by both `E` and `EXP` conservation theorems. -/
theorem runsIn_diagMartProg {d : RatMartingale} (hd : IsMartingale d)
    {p : WordProg} {fuelGen : WordProg → WordProg} {fFn : ℕ → ℕ} {x : Word} {S Cf : ℕ}
    (h1S : 1 ≤ S) (h2n : 2 ^ (x.length + 1) + 4 ≤ S)
    (hf : ∀ (j : ℕ) (w : List Bool), j < wordToNat x + 1 → w.length = j →
      RunsIn (fun _ => false) (fuelGen (.unop .natSucc (.unop .wordLen (.var 1))))
        [.nat j, .word w, .word x] (.nat (fFn (j + 1))) (Cf * S) ∧ fFn (j + 1) ≤ S)
    (hp : ∀ w : List Bool, w.length ≤ wordToNat x + 1 →
      RunsIn (fun _ => false) p [.word w] (.rat (d w)) (fFn w.length)) :
    let C := valSize (.nat (encodeWordProg p)) + Cf + 32
    RunsIn (fun _ => false) (diagMartProg p fuelGen) [.word x] (.bool (diagMartLang d x))
      ((4 * C + 16) * (S * S)) := by
  intro C
  set idx := wordToNat x
  have hidx_lt : idx + 1 ≤ 2 ^ (x.length + 1) := by have := (wordToNat_bounds x).2; omega
  have hfail := diagMartLang_fails hd
  have hbody : ∀ j < idx + 1,
      RunsIn (fun _ => false)
        (.binop .wordAppend (.var 1)
          (.binop .wordCons (.binop .ratLe
            (callPureProg p (fuelGen (.unop .natSucc (.unop .wordLen (.var 1))))
              (.binop .wordAppend (.var 1) (.binop .wordCons (.constBool true) .nilWord)))
            (callPureProg p (fuelGen (.unop .natSucc (.unop .wordLen (.var 1))))
              (.binop .wordAppend (.var 1) (.binop .wordCons (.constBool false) .nilWord))))
            .nilWord))
        [.nat j, .word (diagMartPrefix d j), .word x]
        (.word (diagMartPrefix d (j + 1))) (4 * C * S) := by
    intro j hj
    set w := diagMartPrefix d j
    have hwl : w.length = j := (hfail.1 j).1
    let envB : List Val := [.nat j, .word w, .word x]
    have hv1 := runsIn_var (fun _ => false) envB 1
    simp only [envB, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.getD_some] at hv1
    obtain ⟨hpf, hfS⟩ := hf j w hj hwl
    have hcall : ∀ b : Bool, RunsIn (fun _ => false)
        (callPureProg p (fuelGen (.unop .natSucc (.unop .wordLen (.var 1))))
          (.binop .wordAppend (.var 1) (.binop .wordCons (.constBool b) .nilWord)))
        envB (.rat (d (w ++ [b]))) (C * S) := by
      intro b
      have hcons := runsIn_binop (op := .wordCons) (runsIn_constBool (fun _ => false) envB b)
        (runsIn_nilWord (fun _ => false) envB)
      simp only [evalBinOp] at hcons
      have happ := runsIn_binop (op := .wordAppend) hv1 hcons
      simp only [evalBinOp] at happ
      have hmb := hp (w ++ [b]) (by simp [hwl]; omega)
      have hlen_wb : (w ++ [b]).length = j + 1 := by simp [hwl]
      rw [hlen_wb] at hmb
      refine runsIn_mono ?_ (runsIn_callPureProg hpf happ hmb)
      have hvw : valSize (.word w) ≤ S := by simp [valSize, hwl]; omega
      have hvwb : valSize (.word (w ++ [b])) ≤ 2 * S := by simp [valSize, hwl]; omega
      have hvs_d : valSize (.rat (d (w ++ [b]))) ≤ S := le_trans hmb.valSize_le hfS
      have hvs_pd : valSize (.pair (.bool true) (.rat (d (w ++ [b])))) ≤ S + 2 := by
        rw [valSize_pair, valSize_bool]; omega
      have hvb1 : valSize (.bool b) = 1 := valSize_bool b
      have hv1b : valSize (.word [b]) = 2 := by simp [valSize]
      have hpe : valSize (.nat (encodeWordProg p)) ≤
          valSize (.nat (encodeWordProg p)) * S := Nat.le_mul_of_pos_right _ h1S
      have hC_exp : C * S = valSize (.nat (encodeWordProg p)) * S + Cf * S + 32 * S := by
        dsimp only [C]; ring
      omega
    have hcmp := runsIn_binop (op := .ratLe) (hcall true) (hcall false)
    simp only [evalBinOp] at hcmp
    have hcons := runsIn_binop (op := .wordCons) hcmp (runsIn_nilWord (fun _ => false) envB)
    simp only [evalBinOp] at hcons
    have happ := runsIn_binop (op := .wordAppend) hv1 hcons
    simp only [evalBinOp] at happ
    refine runsIn_mono ?_ happ
    have hvw : valSize (.word w) ≤ S := by simp [valSize, hwl]; omega
    have hvw1 : valSize (.word (w ++ [decide (d (w ++ [true]) ≤ d (w ++ [false]))])) ≤ 2 * S := by
      simp [valSize, hwl]; omega
    have hvb : valSize (.bool (decide (d (w ++ [true]) ≤ d (w ++ [false])))) = 1 := valSize_bool _
    have hv1b : valSize (.word [decide (d (w ++ [true]) ≤ d (w ++ [false]))]) = 2 := by
      simp [valSize]
    have : 16 * S ≤ C * S := Nat.mul_le_mul_right S (by dsimp only [C]; omega)
    have h4C : 4 * C * S = 2 * (C * S) + C * S + C * S := by ring
    omega
  have hv0 := runsIn_var0 (fun _ => false) (.word x) []
  have hw2n := runsIn_unop (op := .wordToNat) hv0
  simp only [evalUnaryOp] at hw2n
  have hcnt := runsIn_unop (op := .natSucc) hw2n
  simp only [evalUnaryOp] at hcnt
  have hfd := runsIn_foldNat_inv (fun i => .word (diagMartPrefix d i)) hcnt
    (runsIn_nilWord (fun _ => false) [.word x]) hbody
  have hget := runsIn_binop (op := .wordGet) hw2n hfd
  simp only [evalBinOp] at hget
  refine runsIn_mono ?_ hget
  have hvx : valSize (.word x) ≤ S := by
    have := nat_le_two_pow x.length; simp [valSize]; omega
  have hvidx : valSize (.nat idx) ≤ S := by have := log2_le_self idx; simp [valSize]; omega
  have hvidx1 : valSize (.nat (idx + 1)) ≤ S := by
    have := log2_le_self (idx + 1); simp [valSize]; omega
  have hvb : valSize (.bool ((diagMartPrefix d (idx + 1)).getD idx false)) = 1 := valSize_bool _
  have hmul : (idx + 1) * (4 * C * S + 1) ≤ (4 * C + 1) * S * S := by
    have h1 : 4 * C * S + 1 ≤ (4 * C + 1) * S := by
      have : (4 * C + 1) * S = 4 * C * S + S := by ring
      omega
    calc (idx + 1) * (4 * C * S + 1) ≤ S * ((4 * C + 1) * S) := Nat.mul_le_mul (by omega) h1
      _ = (4 * C + 1) * S * S := by ring
  have hS_SS : S ≤ S * S := Nat.le_mul_of_pos_right S h1S
  have hsplit : (4 * C + 16) * (S * S) = (4 * C + 1) * S * S + 15 * (S * S) := by ring
  dsimp only [idx] at hvidx hvidx1 hvb hmul
  omega

/-- **Lutz Measure Conservation for `E` (`not_hasPMeasureZero_inE`):**
`InE` does not have `p`-measure zero. -/
theorem not_hasPMeasureZero_inE : ¬ HasPMeasureZero InE := by
  rintro ⟨M, hM⟩
  let fGen := fun nE => polyFuelProg M.c M.k nE
  have hof : (diagMartProg M.prog fGen).IsOracleFree :=
    ⟨trivial, trivial, trivial, ⟨trivial, ⟨⟨
      callPureProg_isOracleFree _ (polyFuelProg_isOracleFree _ _ trivial) ⟨trivial, ⟨trivial, trivial⟩⟩,
      callPureProg_isOracleFree _ (polyFuelProg_isOracleFree _ _ trivial) ⟨trivial, ⟨trivial, trivial⟩⟩⟩,
      trivial⟩⟩⟩
  let Cf := valSize (.nat M.c) + M.k * (2 * 4 + 3 * M.k * 4 + 10) + M.c * 4 + 10
  let C := valSize (.nat (encodeWordProg M.prog)) + Cf + 32
  have hinE : InE (diagMartLang M.d) := by
    refine ⟨diagMartProg M.prog fGen, 4 * C + 6 * M.k + 4 * M.c + 32, hof, fun x => ?_⟩
    set n := x.length
    set S := (M.c + 1) * (2 ^ (n + 1) + 4) ^ (M.k + 1)
    have h2n_pos : 1 ≤ 2 ^ (n + 1) + 4 := Nat.le_add_left 1 _
    have h1S : 1 ≤ S := Nat.mul_pos (by omega) (Nat.one_le_pow _ _ h2n_pos)
    have h2n_pow : 2 ^ (n + 1) + 4 ≤ (2 ^ (n + 1) + 4) ^ (M.k + 1) := by
      calc 2 ^ (n + 1) + 4 = (2 ^ (n + 1) + 4) ^ 1 := (pow_one _).symm
        _ ≤ _ := Nat.pow_le_pow_right h2n_pos (by omega)
    have h2n : 2 ^ (n + 1) + 4 ≤ S :=
      le_trans h2n_pow (Nat.le_mul_of_pos_left _ (by omega))
    have hrun := runsIn_diagMartProg M.isMart (fFn := fun m => M.c * (m + 1) ^ M.k) (Cf := Cf)
      (S := S) h1S h2n (fun j w hj hwl => by
        have hv1 := runsIn_var (fun _ => false) [.nat j, .word w, .word x] 1
        simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
          List.getElem?_cons_zero, Option.getD_some] at hv1
        have hlen1 := runsIn_unop (op := .natSucc) (runsIn_unop (op := .wordLen) hv1)
        simp only [evalUnaryOp, hwl] at hlen1
        have hidx : wordToNat x + 1 ≤ 2 ^ (n + 1) := by have := (wordToNat_bounds x).2; dsimp only [n]; omega
        have hpow : (j + 1 + 1) ^ M.k ≤ (2 ^ (n + 1) + 4) ^ (M.k + 1) :=
          le_trans (Nat.pow_le_pow_left (by omega) M.k)
            (Nat.pow_le_pow_right h2n_pos (Nat.le_succ M.k))
        refine ⟨runsIn_mono ?_ (runsIn_polyFuelProg hlen1 M.c M.k),
          Nat.mul_le_mul (by omega) hpow⟩
        have hvw : valSize (.word w) ≤ S := by simp [valSize, hwl]; omega
        have hvj : valSize (.nat j) ≤ S := by have := log2_le_self j; simp [valSize]; omega
        have hvj1 : valSize (.nat (j + 1)) ≤ S := by
          have := log2_le_self (j + 1); simp [valSize]; omega
        exact polyFuelProg_cost_le (n := j + 1) (A := 4) h1S (by omega) (by omega)
          (le_trans (le_trans hpow (Nat.le_mul_of_pos_left _ (by omega))) (by omega : S ≤ 4 * S)))
      (fun w _ => M.computes w)
    refine runsIn_mono ?_ hrun
    have hS_le : S ≤ 2 ^ ((M.c + 1) + (n + 3) * (M.k + 1)) := by
      have h1 : M.c + 1 ≤ 2 ^ (M.c + 1) := nat_le_two_pow _
      have h2 : 2 ^ (n + 1) + 4 ≤ 2 ^ (n + 3) := by
        have : 2 ^ (n + 3) = 4 * 2 ^ (n + 1) := by
          rw [show n + 3 = n + 1 + 2 by omega, pow_add]; ring
        have : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow; omega
      have h3 : (2 ^ (n + 1) + 4) ^ (M.k + 1) ≤ 2 ^ ((n + 3) * (M.k + 1)) := by
        calc _ ≤ (2 ^ (n + 3)) ^ (M.k + 1) := Nat.pow_le_pow_left h2 _
          _ = 2 ^ ((n + 3) * (M.k + 1)) := (pow_mul 2 _ _).symm
      rw [pow_add]; exact Nat.mul_le_mul h1 h3
    have hC_le : 4 * C + 16 ≤ 2 ^ (4 * C + 16) := nat_le_two_pow _
    calc (4 * C + 16) * (S * S)
        ≤ 2 ^ (4 * C + 16) * (2 ^ ((M.c + 1) + (n + 3) * (M.k + 1)) *
            2 ^ ((M.c + 1) + (n + 3) * (M.k + 1))) :=
          Nat.mul_le_mul hC_le (Nat.mul_le_mul hS_le hS_le)
      _ = 2 ^ (4 * C + 16 + 2 * (M.c + 1) + 2 * ((n + 3) * (M.k + 1))) := by
          rw [← pow_add, ← pow_add]; ring_nf
      _ ≤ 2 ^ ((4 * C + 6 * M.k + 4 * M.c + 32) * (n + 1)) := Nat.pow_le_pow_right (by omega) (by
          have : 2 * ((n + 3) * (M.k + 1)) ≤ 6 * (M.k + 1) * (n + 1) := by nlinarith
          nlinarith)
  exact (diagMartLang_fails M.isMart).2 (hM (diagMartLang M.d) hinE)

/-- **Lutz Measure Conservation for `EXP` (`not_hasP2MeasureZero_inEXP`):**
`InEXP` does not have `p₂`-measure zero. -/
theorem not_hasP2MeasureZero_inEXP : ¬ HasP2MeasureZero InEXP := by
  rintro ⟨M, hM⟩
  let fGen := fun nE => p2FuelProg M.c M.k nE
  have hof : (diagMartProg M.prog fGen).IsOracleFree :=
    ⟨trivial, trivial, trivial, ⟨trivial, ⟨⟨
      callPureProg_isOracleFree _ (p2FuelProg_isOracleFree _ _ trivial) ⟨trivial, ⟨trivial, trivial⟩⟩,
      callPureProg_isOracleFree _ (p2FuelProg_isOracleFree _ _ trivial) ⟨trivial, ⟨trivial, trivial⟩⟩⟩,
      trivial⟩⟩⟩
  let Cf := valSize (.nat M.c) + M.k * (24 + 4 * M.k) + 16
  let C := valSize (.nat (encodeWordProg M.prog)) + Cf + 32
  let Cexp := 4 * C + 2 * (M.c + 2) * 3 ^ (M.k + 1) + 32
  have hinEXP : InEXP (diagMartLang M.d) := by
    refine ⟨diagMartProg M.prog fGen, Cexp, M.k + 1, hof, fun x => ?_⟩
    set n := x.length
    set Ln := n + 3
    set E := M.c * Ln ^ M.k
    set E2 := (M.c + 2) * Ln ^ (M.k + 1)
    set S := 2 ^ E2
    have h1S : 1 ≤ S := Nat.one_le_two_pow
    have hE_le : E ≤ E2 :=
      le_trans (Nat.mul_le_mul_left M.c (Nat.pow_le_pow_right (by omega) (by omega)))
        (Nat.mul_le_mul_right _ (by omega))
    have hLn_le : Ln ≤ E2 := by
      have : Ln ≤ Ln ^ (M.k + 1) := by
        calc Ln = Ln ^ 1 := (pow_one _).symm
          _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
      dsimp only [E2]; nlinarith
    have h2n : 2 ^ (n + 1) + 4 ≤ S := by
      have : 2 ^ (n + 1) + 4 ≤ 2 ^ Ln := by
        have : 2 ^ Ln = 4 * 2 ^ (n + 1) := by
          dsimp only [Ln]; rw [show n + 3 = n + 1 + 2 by omega, pow_add]; ring
        have : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow; omega
      exact le_trans this (Nat.pow_le_pow_right (by omega) hLn_le)
    have hrun := runsIn_diagMartProg M.isMart
      (fFn := fun m => 2 ^ (M.c * (Nat.log 2 (m + 2) + 1) ^ M.k)) (Cf := Cf) (S := S) h1S h2n
      (fun j w hj hwl => by
        have hv1 := runsIn_var (fun _ => false) [.nat j, .word w, .word x] 1
        simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
          List.getElem?_cons_zero, Option.getD_some] at hv1
        have hlen1 := runsIn_unop (op := .natSucc) (runsIn_unop (op := .wordLen) hv1)
        simp only [evalUnaryOp, hwl] at hlen1
        have hidx : wordToNat x + 1 ≤ 2 ^ (n + 1) := by have := (wordToNat_bounds x).2; dsimp only [n]; omega
        have hlog : Nat.log 2 (j + 1 + 2) + 1 ≤ Ln := by
          have hlt : j + 1 + 2 < 2 ^ (n + 3) := by
            have : 2 ^ (n + 3) = 4 * 2 ^ (n + 1) := by
              rw [show n + 3 = n + 1 + 2 by omega, pow_add]; ring
            have : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow; omega
          have := (Nat.log_lt_iff_lt_pow (by norm_num : 1 < 2) (by omega)).mpr hlt
          dsimp only [Ln]; omega
        have hexp : M.c * (Nat.log 2 (j + 1 + 2) + 1) ^ M.k ≤ E2 :=
          le_trans (Nat.mul_le_mul_left M.c (Nat.pow_le_pow_left hlog M.k)) hE_le
        have hvw : valSize (.word w) ≤ S := by simp [valSize, hwl]; omega
        have hvj : valSize (.nat j) ≤ S := by have := log2_le_self j; simp [valSize]; omega
        have hvj1 : valSize (.nat (j + 1)) ≤ S := by
          have := log2_le_self (j + 1); simp [valSize]; omega
        exact ⟨p2FuelProg_cost_le hlen1 M.c M.k h1S (by omega) (by omega)
          (le_trans hexp (nat_le_two_pow E2)), Nat.pow_le_pow_right (by omega) hexp⟩)
      (fun w _ => M.computes w)
    refine runsIn_mono ?_ hrun
    have hC_le : 4 * C + 16 ≤ 2 ^ (4 * C + 16) := nat_le_two_pow _
    have hLn3 : Ln ^ (M.k + 1) ≤ 3 ^ (M.k + 1) * (n + 1) ^ (M.k + 1) := by
      calc Ln ^ (M.k + 1) ≤ (3 * (n + 1)) ^ (M.k + 1) := Nat.pow_le_pow_left (by dsimp only [Ln]; omega) _
        _ = 3 ^ (M.k + 1) * (n + 1) ^ (M.k + 1) := Nat.mul_pow 3 _ _
    have h1p : 1 ≤ (n + 1) ^ (M.k + 1) := Nat.one_le_pow _ _ (by omega)
    calc (4 * C + 16) * (S * S) ≤ 2 ^ (4 * C + 16) * (2 ^ E2 * 2 ^ E2) :=
          Nat.mul_le_mul_right _ hC_le
      _ = 2 ^ (4 * C + 16 + 2 * E2) := by rw [← pow_add, ← pow_add]; ring_nf
      _ ≤ 2 ^ (Cexp * (n + 1) ^ (M.k + 1)) := Nat.pow_le_pow_right (by omega) (by
          have h2E : 2 * E2 ≤ 2 * (M.c + 2) * 3 ^ (M.k + 1) * (n + 1) ^ (M.k + 1) := by
            have := Nat.mul_le_mul_left (2 * (M.c + 2)) hLn3
            dsimp only [E2]; linarith
          have h4C : 4 * C + 16 ≤ (4 * C + 32) * (n + 1) ^ (M.k + 1) :=
            le_trans (by omega) (Nat.le_mul_of_pos_right _ h1p)
          have hsp : Cexp * (n + 1) ^ (M.k + 1) =
              (4 * C + 32) * (n + 1) ^ (M.k + 1) +
              2 * (M.c + 2) * 3 ^ (M.k + 1) * (n + 1) ^ (M.k + 1) := by dsimp only [Cexp]; ring
          omega)
  exact (diagMartLang_fails M.isMart).2 (hM (diagMartLang M.d) hinEXP)

/-- Self-clocked `P`-predictor bit for program code `e` at step `j`. -/
def pSelfClockPred (e j : ℕ) : Option Bool :=
  match evalProgAux (fun _ => false) j [.word (natToWord j)] (decodeWordProg e) with
  | some ⟨(.bool b, _), _⟩ => some b
  | _ => none

/-- Exact rational martingale betting all capital on `pSelfClockPred e j` whenever it halts with
a Boolean answer, and holding capital constant otherwise. -/
def pSelfClockMart (e : ℕ) : RatMartingale :=
  fun w =>
    let st := (List.range w.length).foldl (fun (acc : Bool × ℕ) j =>
      match pSelfClockPred e j with
      | none => acc
      | some pred =>
        if w.getD j false == pred then (acc.1, acc.2 + 1) else (false, acc.2)) (true, 0)
    if st.1 then ((2 ^ st.2 : ℕ) : ℚ) else 0

/-- `pSelfClockMart e` is an exact rational martingale for every code `e`. -/
theorem isMartingale_pSelfClockMart (e : ℕ) : IsMartingale (pSelfClockMart e) := by
  let stepFn (w : List Bool) (acc : Bool × ℕ) (j : ℕ) : Bool × ℕ :=
    match pSelfClockPred e j with
    | none => acc
    | some pred => if w.getD j false == pred then (acc.1, acc.2 + 1) else (false, acc.2)
  have hcongr : ∀ (w : List Bool) (b : Bool) (k : ℕ), k ≤ w.length →
      (List.range k).foldl (stepFn (w ++ [b])) (true, 0) =
      (List.range k).foldl (stepFn w) (true, 0) := by
    intro w b k hk; induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      simp only [stepFn, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : k < w.length)]
  refine ⟨fun w => by unfold pSelfClockMart; dsimp only; split_ifs <;> positivity, fun w => ?_⟩
  set st := (List.range w.length).foldl (stepFn w) (true, 0)
  have hstep : ∀ b : Bool,
      (List.range (w ++ [b]).length).foldl (stepFn (w ++ [b])) (true, 0) =
      match pSelfClockPred e w.length with
      | none => st
      | some pred => if b == pred then (st.1, st.2 + 1) else (false, st.2) := by
    intro b
    rw [List.length_append, List.length_singleton, List.range_succ, List.foldl_append,
      List.foldl_cons, List.foldl_nil, hcongr w b w.length (le_refl _)]
    simp only [stepFn, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (le_refl w.length), Nat.sub_self, List.getElem?_cons_zero,
      Option.getD_some, st]
  unfold pSelfClockMart
  change 2 * (if st.1 then ((2 ^ st.2 : ℕ) : ℚ) else 0) =
    (if ((List.range (w ++ [false]).length).foldl (stepFn (w ++ [false])) (true, 0)).1 then _ else 0) +
    (if ((List.range (w ++ [true]).length).foldl (stepFn (w ++ [true])) (true, 0)).1 then _ else 0)
  rw [hstep false, hstep true]
  cases hp : pSelfClockPred e w.length with
  | none => dsimp only; split_ifs <;> ring
  | some pred => cases pred <;> cases hst : st.1 <;> simp [pow_succ] <;> ring

/-- **Lutz `P`-Measure Zero (`hasPMeasureZero_inP`):** `InP` has `p`-measure zero. -/
theorem hasPMeasureZero_inP : HasPMeasureZero InP := by
  let simRes : WordProg := .simProg (.unop .fst (.var 2)) (.var 0) (.unop .natToWord (.var 0))
  let loopBody : WordProg :=
    .letIn simRes
      (.ite (.unop .fst (.var 0))
        (.letIn (.unop .snd (.var 0))
          (.ite (.binop .boolEq (.var 0) (.var 0))
            (.ite (.binop .boolEq (.binop .wordGet (.var 2) (.unop .snd (.var 4))) (.var 0))
              (.binop .mkPair (.unop .fst (.var 3)) (.unop .natSucc (.unop .snd (.var 3))))
              (.binop .mkPair (.constBool false) (.unop .snd (.var 3))))
            (.var 3)))
        (.var 2))
  let prog : WordProg :=
    .letIn (.foldNat (.unop .wordLen (.unop .snd (.var 0)))
        (.binop .mkPair (.constBool true) (.constNat 0)) loopBody)
      (.ite (.unop .fst (.var 0))
        (.unop .ratOfNat (.unop .natPow2 (.unop .snd (.var 0))))
        (.unop .ratOfNat (.constNat 0)))
  have hof : prog.IsOracleFree :=
    ⟨⟨trivial, ⟨trivial, trivial⟩, ⟨⟨trivial, trivial, trivial⟩, trivial,
      ⟨trivial, ⟨⟨trivial, trivial⟩, ⟨⟨⟨trivial, trivial⟩, trivial⟩, ⟨trivial, trivial⟩,
        ⟨trivial, trivial⟩⟩, trivial⟩⟩, trivial⟩⟩,
      ⟨trivial, trivial, trivial⟩⟩
  let F : PUniformMartingaleFamily :=
    { ds := pSelfClockMart, isMart := isMartingale_pSelfClockMart, prog := prog,
      oracleFree := hof, c := 256, k := 3,
      computes := fun e w hew => by
        set n := w.length; set N := n + 1
        let stepFn (acc : Bool × ℕ) (j : ℕ) : Bool × ℕ :=
          match pSelfClockPred e j with
          | none => acc
          | some pred => if w.getD j false == pred then (acc.1, acc.2 + 1) else (false, acc.2)
        let st : ℕ → Bool × ℕ := fun i => (List.range i).foldl stepFn (true, 0)
        have hst_w : ∀ i, (st i).2 ≤ i := by
          intro i; induction i with
          | zero => simp [st]
          | succ i ih =>
            have hstep_i : st (i + 1) = stepFn (st i) i := by
              dsimp only [st]; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
            rw [hstep_i]; dsimp only [stepFn]
            cases pSelfClockPred e i with
            | none => exact le_trans ih (Nat.le_succ i)
            | some pb => dsimp only; split_ifs <;> dsimp only <;> omega
        have hbody : ∀ j < n,
            RunsIn (fun _ => false) loopBody
              [.nat j, .pair (.bool (st j).1) (.nat (st j).2), .pair (.nat e) (.word w)]
              (.pair (.bool (st (j + 1)).1) (.nat (st (j + 1)).2)) (128 * N) := by
          intro j hj
          let envB : List Val :=
            [.nat j, .pair (.bool (st j).1) (.nat (st j).2), .pair (.nat e) (.word w)]
          have hv0 := runsIn_var (fun _ => false) envB 0
          have hv2 := runsIn_var (fun _ => false) envB 2
          simp only [envB, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD_some] at hv0 hv2
          have hfst2 := runsIn_unop (op := .fst) hv2; simp only [evalUnaryOp] at hfst2
          have hnw := runsIn_unop (op := .natToWord) hv0; simp only [evalUnaryOp] at hnw
          have hsim := runsIn_simProg_any hfst2 hv0 hnw
          set res := match evalProgAux (fun _ => false) j [.word (natToWord j)] (decodeWordProg e) with
            | some ⟨(out, _), _⟩ => Val.pair (.bool true) out | none => Val.pair (.bool false) (.nat 0)
          have hres_vs : valSize res ≤ j + 4 := by
            dsimp only [res]
            cases h : evalProgAux (fun _ => false) j [.word (natToWord j)] (decodeWordProg e) with
            | none => simp [valSize_pair, valSize_bool, valSize]
            | some r =>
              have := evalProgAux_valSize_le (fun _ => false) j _ _ r h
              rcases r with ⟨⟨out, rem⟩, hrem⟩
              dsimp only at this
              rw [valSize_pair, valSize_bool]; omega
          have hst_next : st (j + 1) = stepFn (st j) j := by
            dsimp only [st]; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          have hvs_e : valSize (.nat e) ≤ N := by have := log2_le_self e; simp [valSize]; omega
          have hvs_w : valSize (.word w) ≤ N := by simp [valSize]; omega
          have hvs_ew : valSize (.pair (.nat e) (.word w)) ≤ 3 * N := by rw [valSize_pair]; omega
          have hvs_j : valSize (.nat j) ≤ N := by have := log2_le_self j; simp [valSize]; omega
          have hvs_nj : valSize (.word (natToWord j)) ≤ N := by
            have := natToWord_length_le_log2 j; have := log2_le_self (j + 1); simp [valSize]; omega
          have hvs_st : valSize (.pair (.bool (st j).1) (.nat (st j).2)) ≤ 3 * N := by
            have := hst_w j; have := log2_le_self (st j).2; rw [valSize_pair, valSize_bool]; simp [valSize]; omega
          let env1 : List Val := res :: envB
          have h1v0 := runsIn_var (fun _ => false) env1 0
          have h1v2 := runsIn_var (fun _ => false) env1 2
          simp only [env1, envB, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD_some] at h1v0 h1v2
          have h1fst := runsIn_unop (op := .fst) h1v0
          have hlet_body : RunsIn (fun _ => false)
              (.ite (.unop .fst (.var 0)) (.letIn (.unop .snd (.var 0))
                (.ite (.binop .boolEq (.var 0) (.var 0))
                  (.ite (.binop .boolEq (.binop .wordGet (.var 2) (.unop .snd (.var 4))) (.var 0))
                    (.binop .mkPair (.unop .fst (.var 3)) (.unop .natSucc (.unop .snd (.var 3))))
                    (.binop .mkPair (.constBool false) (.unop .snd (.var 3)))) (.var 3))) (.var 2))
              env1 (.pair (.bool (st (j + 1)).1) (.nat (st (j + 1)).2)) (80 * N) := by
            cases hev : evalProgAux (fun _ => false) j [.word (natToWord j)] (decodeWordProg e) with
            | none =>
              have hre : res = .pair (.bool false) (.nat 0) := by simp [res, hev]
              have hse : st (j + 1) = st j := by rw [hst_next]; simp [stepFn, pSelfClockPred, hev]
              have h1fst' : RunsIn (fun _ => false) (.unop .fst (.var 0)) env1 (.bool false)
                  (valSize res + 1 + valSize (.bool false) + 1) := by
                have heq : evalUnaryOp .fst res = .bool false := by rw [hre]; rfl
                rwa [heq] at h1fst
              rw [hse]; refine runsIn_mono ?_ (runsIn_ite_false h1fst' h1v2)
              have := valSize_bool false; omega
            | some r =>
              have hout_raw := evalProgAux_valSize_le (fun _ => false) j _ _ r hev
              rcases r with ⟨⟨out, rem⟩, hrem⟩
              dsimp only at hout_raw
              have hre : res = .pair (.bool true) out := by simp [res, hev]
              have hout_vs : valSize out ≤ j + 4 := by omega
              have h1fst' : RunsIn (fun _ => false) (.unop .fst (.var 0)) env1 (.bool true)
                  (valSize res + 1 + valSize (.bool true) + 1) := by
                have heq : evalUnaryOp .fst res = .bool true := by rw [hre]; rfl
                rwa [heq] at h1fst
              have h1snd := runsIn_unop (op := .snd) h1v0
              have h1snd' : RunsIn (fun _ => false) (.unop .snd (.var 0)) env1 out
                  (valSize res + 1 + valSize out + 1) := by
                have heq : evalUnaryOp .snd res = out := by rw [hre]; rfl
                rwa [heq] at h1snd
              let env2 : List Val := out :: env1
              have h2v0 := runsIn_var (fun _ => false) env2 0
              have h2v2 := runsIn_var (fun _ => false) env2 2
              have h2v3 := runsIn_var (fun _ => false) env2 3
              have h2v4 := runsIn_var (fun _ => false) env2 4
              simp only [env2, env1, envB, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
                List.getElem?_cons_succ, Option.getD_some] at h2v0 h2v2 h2v3 h2v4
              have htest := runsIn_binop (op := .boolEq) h2v0 h2v0
              have hinner : RunsIn (fun _ => false)
                  (.ite (.binop .boolEq (.var 0) (.var 0))
                    (.ite (.binop .boolEq (.binop .wordGet (.var 2) (.unop .snd (.var 4))) (.var 0))
                      (.binop .mkPair (.unop .fst (.var 3)) (.unop .natSucc (.unop .snd (.var 3))))
                      (.binop .mkPair (.constBool false) (.unop .snd (.var 3)))) (.var 3))
                  env2 (.pair (.bool (st (j + 1)).1) (.nat (st (j + 1)).2)) (64 * N) := by
                have hvs_sn : valSize (.nat (st j).2) ≤ N := by
                  have := hst_w j; have := log2_le_self (st j).2; simp [valSize]; omega
                have hvs_sn1 : valSize (.nat ((st j).2 + 1)) ≤ N := by
                  have := hst_w j; have := log2_le_self ((st j).2 + 1); simp [valSize]; omega
                have hite_val := runsIn_ite_val (vt := .pair (.bool (st (j + 1)).1) (.nat (st (j + 1)).2))
                  (ve := .pair (.bool (st (j + 1)).1) (.nat (st (j + 1)).2)) htest
                  (fun hbt => by
                    rw [evalBinOp_boolEq_self_toBool] at hbt
                    cases out with
                    | bool pb =>
                      have hst_pb : st (j + 1) =
                          if w.getD j false == pb then ((st j).1, (st j).2 + 1) else (false, (st j).2) := by
                        rw [hst_next]; simp [stepFn, pSelfClockPred, hev]
                      have h2snd4 := runsIn_unop (op := .snd) h2v4; simp only [evalUnaryOp] at h2snd4
                      have hget := runsIn_binop (op := .wordGet) h2v2 h2snd4; simp only [evalBinOp] at hget
                      have heqb := runsIn_binop (op := .boolEq) hget h2v0; simp only [evalBinOp] at heqb
                      have hfst3 := runsIn_unop (op := .fst) h2v3; simp only [evalUnaryOp] at hfst3
                      have hsnd3 := runsIn_unop (op := .snd) h2v3; simp only [evalUnaryOp] at hsnd3
                      have hsucc3 := runsIn_unop (op := .natSucc) hsnd3; simp only [evalUnaryOp] at hsucc3
                      have hmkW := runsIn_binop (op := .mkPair) hfst3 hsucc3; simp only [evalBinOp] at hmkW
                      have hmkL := runsIn_binop (op := .mkPair)
                        (runsIn_constBool (fun _ => false) env2 false) hsnd3; simp only [evalBinOp] at hmkL
                      have hbr := runsIn_ite (b := (w.getD j false == pb))
                        (t := .binop .mkPair (.unop .fst (.var 3)) (.unop .natSucc (.unop .snd (.var 3))))
                        (e := .binop .mkPair (.constBool false) (.unop .snd (.var 3)))
                        (vt := .pair (.bool (st j).1) (.nat ((st j).2 + 1)))
                        (ve := .pair (.bool false) (.nat (st j).2)) heqb (fun _ => hmkW) (fun _ => hmkL)
                      have hveq : (if (w.getD j false == pb) = true then
                          Val.pair (.bool (st j).1) (.nat ((st j).2 + 1)) else
                          Val.pair (.bool false) (.nat (st j).2)) =
                          Val.pair (.bool (st (j + 1)).1) (.nat (st (j + 1)).2) := by
                        rw [hst_pb]; split_ifs <;> rfl
                      rw [hveq] at hbr
                      refine runsIn_mono (c₂ := 40 * N) ?_ hbr
                      have := valSize_bool pb; have := valSize_bool (w.getD j false)
                      have := valSize_bool (w.getD j false == pb); have := valSize_bool (st j).1
                      have := valSize_bool false
                      have : valSize (.pair (.bool (st j).1) (.nat ((st j).2 + 1))) ≤ 3 * N := by
                        rw [valSize_pair, valSize_bool]; omega
                      have : valSize (.pair (.bool false) (.nat (st j).2)) ≤ 3 * N := by
                        rw [valSize_pair, valSize_bool]; omega
                      omega
                    | nat _ | word _ | pair _ _ | list _ | rat _ => simp at hbt)
                  (fun hbf => by
                    rw [evalBinOp_boolEq_self_toBool] at hbf
                    have hpred : pSelfClockPred e j = none := by
                      cases out with
                      | bool _ => simp at hbf
                      | nat _ | word _ | pair _ _ | list _ | rat _ => simp [pSelfClockPred, hev]
                    have hse : st (j + 1) = st j := by rw [hst_next]; simp [stepFn, hpred]
                    rw [hse]; exact runsIn_mono (c₂ := 40 * N) (by omega) h2v3)
                simp only [ite_self] at hite_val
                refine runsIn_mono ?_ hite_val
                have htvs : valSize (evalBinOp .boolEq out out) ≤ 2 := by
                  cases out <;> simp [evalBinOp, valSize_bool, valSize]
                omega
              refine runsIn_mono ?_ (runsIn_ite_true h1fst' (runsIn_letIn h1snd' hinner))
              have := valSize_bool true; omega
          have hsim' : RunsIn (fun _ => false) simRes envB res
              ((valSize (.pair (.nat e) (.word w)) + 1 + valSize (.nat e) + 1) +
                (valSize (.nat j) + 1) + (valSize (.nat j) + 1 + valSize (.word (natToWord j)) + 1) +
                j + valSize res + 1) := hsim
          refine runsIn_mono ?_ (runsIn_letIn hsim' hlet_body)
          omega
        have hv0 := runsIn_var0 (fun _ => false) (.pair (.nat e) (.word w)) []
        have hsnd0 := runsIn_unop (op := .snd) hv0; simp only [evalUnaryOp] at hsnd0
        have hlen0 := runsIn_unop (op := .wordLen) hsnd0; simp only [evalUnaryOp] at hlen0
        have hinit := runsIn_binop (op := .mkPair)
          (runsIn_constBool (fun _ => false) [.pair (.nat e) (.word w)] true)
          (runsIn_constNat (fun _ => false) [.pair (.nat e) (.word w)] 0)
        simp only [evalBinOp] at hinit
        have hfd := runsIn_foldNat_inv (fun i => .pair (.bool (st i).1) (.nat (st i).2)) hlen0
          (by simpa [st] using hinit) hbody
        let envF : List Val := [.pair (.bool (st n).1) (.nat (st n).2), .pair (.nat e) (.word w)]
        have hfv0 := runsIn_var (fun _ => false) envF 0
        simp only [envF, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some] at hfv0
        have hffst := runsIn_unop (op := .fst) hfv0; simp only [evalUnaryOp] at hffst
        have hfsnd := runsIn_unop (op := .snd) hfv0; simp only [evalUnaryOp] at hfsnd
        have hfpow := runsIn_unop (op := .natPow2) hfsnd; simp only [evalUnaryOp] at hfpow
        have hfrat1 := runsIn_unop (op := .ratOfNat) hfpow; simp only [evalUnaryOp] at hfrat1
        have hfrat0 := runsIn_unop (op := .ratOfNat) (runsIn_constNat (fun _ => false) envF 0)
        simp only [evalUnaryOp] at hfrat0
        have hite := runsIn_ite (b := (st n).1)
          (t := .unop .ratOfNat (.unop .natPow2 (.unop .snd (.var 0))))
          (e := .unop .ratOfNat (.constNat 0))
          (vt := .rat ((2 ^ (st n).2 : ℕ) : ℚ)) (ve := .rat (0 : ℚ)) hffst
          (fun _ => hfrat1) (fun _ => hfrat0)
        have hletF := runsIn_letIn hfd hite
        have hveq : (if (st n).1 then Val.rat ((2 ^ (st n).2 : ℕ) : ℚ) else Val.rat 0) =
            Val.rat (pSelfClockMart e w) := by
          unfold pSelfClockMart
          change (if (st n).1 = true then Val.rat ((2 ^ (st n).2 : ℕ) : ℚ) else Val.rat 0) =
            Val.rat (if (st n).1 = true then ((2 ^ (st n).2 : ℕ) : ℚ) else 0)
          cases (st n).1 <;> rfl
        rw [hveq] at hletF
        refine runsIn_mono ?_ hletF
        have hvs_e : valSize (.nat e) ≤ N := by have := log2_le_self e; simp [valSize]; omega
        have hvs_w : valSize (.word w) ≤ N := by simp [valSize]; omega
        have hvs_ew : valSize (.pair (.nat e) (.word w)) ≤ 3 * N := by rw [valSize_pair]; omega
        have hvs_n : valSize (.nat n) ≤ N := by have := log2_le_self n; simp [valSize]; omega
        have hvs_init : valSize (.pair (.bool true) (.nat 0)) = 3 := by
          rw [valSize_pair, valSize_bool]; simp [valSize]
        have hvs_st : valSize (.pair (.bool (st n).1) (.nat (st n).2)) ≤ 3 * N := by
          have := hst_w n; have := log2_le_self (st n).2; rw [valSize_pair, valSize_bool]; simp [valSize]; omega
        have hvs_sn : valSize (.nat (st n).2) ≤ N := by
          have := hst_w n; have := log2_le_self (st n).2; simp [valSize]; omega
        have hvs_2sn : valSize (.nat (2 ^ (st n).2)) ≤ N := by
          have := hst_w n; simp [valSize, Nat.log_pow (by omega : 1 < 2)]; omega
        have hvs_rat1 : valSize (.rat ((2 ^ (st n).2 : ℕ) : ℚ)) ≤ 2 * N := by
          have := hst_w n; simp [valSize, Nat.log_pow (by omega : 1 < 2)]; omega
        have hvs_rat0 : valSize (.rat ((0 : ℕ) : ℚ)) = 2 := by simp [valSize]
        have := valSize_bool (st n).1; have := valSize_bool true
        have hv0' : valSize (.nat 0) = 1 := by simp [valSize]
        have hN3 : N ≤ N ^ 3 := le_trans (le_of_eq (pow_one N).symm) (Nat.pow_le_pow_right (by omega) (by omega))
        have hN2 : N * N ≤ N ^ 3 := le_trans (le_of_eq (pow_two N).symm) (Nat.pow_le_pow_right (by omega) (by omega))
        have hmul : n * (128 * N + 1) ≤ 129 * N ^ 3 := by
          calc n * (128 * N + 1) ≤ N * (129 * N) := Nat.mul_le_mul (by omega) (by omega)
            _ = 129 * (N * N) := by ring
            _ ≤ 129 * N ^ 3 := Nat.mul_le_mul_left 129 hN2
        dsimp only [n] at hvs_n hmul
        omega }
  refine hasPMeasureZero_mono ?_ (bvm99_p_union_measure_zero F)
  intro L hL
  rcases hL with ⟨P, hP⟩
  refine Set.mem_iUnion.mpr ⟨encodeWordProg P.prog, ?_⟩
  change Succeeds (pSelfClockMart (encodeWordProg P.prog)) L
  set e := encodeWordProg P.prog
  have hsound : ∀ j b, pSelfClockPred e j = some b → b = L (natToWord j) := by
    intro j b hb
    unfold pSelfClockPred at hb; rw [decodeWordProg_encodeWordProg] at hb
    cases h : evalProgAux (fun _ => false) j [.word (natToWord j)] P.prog with
    | none => simp [h] at hb
    | some r =>
      rcases r with ⟨⟨v, rem⟩, hrem⟩; simp only [h] at hb
      cases v with
      | bool b' =>
        simp only [Option.some.injEq] at hb; subst hb
        obtain ⟨⟨⟨v2, r2⟩, hr2⟩, hev2, hv2, _⟩ := hP (natToWord j) _ (le_refl _)
        dsimp only at hv2; subst hv2; exact Val.bool.inj (evalProgAux_unique h hev2)
      | _ => cases hb
  obtain ⟨M0, hM0⟩ := log2_pow_le_linear (P.k + 1)
  let J₀ := 2 ^ (2 * (P.c + 1) * (M0 + 1)) + 2
  have hJ₀ : ∀ j ≥ J₀, pSelfClockPred e j = some (L (natToWord j)) := by
    intro j hj
    have hlog_ge : 2 * (P.c + 1) * (M0 + 1) ≤ Nat.log 2 (j + 2) + 1 := by
      have hpow : 2 ^ (2 * (P.c + 1) * (M0 + 1)) ≤ j + 2 := by dsimp only [J₀] at hj; omega
      have := (Nat.le_log_iff_pow_le (by norm_num : 1 < 2) (by omega)).mpr hpow
      omega
    have hmul1 : 2 * (P.c + 1) * (M0 + 1) * (Nat.log 2 (j + 2) + 1) ^ P.k ≤
        (Nat.log 2 (j + 2) + 1) ^ (P.k + 1) := by
      rw [pow_succ']; exact Nat.mul_le_mul_right _ hlog_ge
    have hmul2 : (Nat.log 2 (j + 2) + 1) ^ (P.k + 1) ≤ M0 * (j + 2) :=
      le_trans (hM0 j) (Nat.mul_le_mul_left M0 (by omega))
    have hmul3 : M0 * (j + 2) ≤ 2 * (M0 + 1) * j := by
      have h1 : 1 ≤ 2 ^ (2 * (P.c + 1) * (M0 + 1)) := Nat.one_le_two_pow
      have hj2 : j + 2 ≤ 2 * j := by dsimp only [J₀] at hj; omega
      calc M0 * (j + 2) ≤ (M0 + 1) * (2 * j) := Nat.mul_le_mul (by omega) hj2
        _ = 2 * (M0 + 1) * j := by ring
    have hmul_all : 2 * (M0 + 1) * ((P.c + 1) * (Nat.log 2 (j + 2) + 1) ^ P.k) ≤
        2 * (M0 + 1) * j := by
      calc _ = 2 * (P.c + 1) * (M0 + 1) * (Nat.log 2 (j + 2) + 1) ^ P.k := by ring
        _ ≤ 2 * (M0 + 1) * j := le_trans (le_trans hmul1 hmul2) hmul3
    have hcost_le : P.c * ((natToWord j).length + 1) ^ P.k ≤ j := by
      have h1 := Nat.le_of_mul_le_mul_left hmul_all (by omega : 0 < 2 * (M0 + 1))
      have h2 : (natToWord j).length + 1 ≤ Nat.log 2 (j + 2) + 1 :=
        Nat.succ_le_succ (le_trans (natToWord_length_le_log2 j) (Nat.log_mono_right (by omega)))
      exact le_trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left h2 P.k)) h1
    obtain ⟨⟨⟨v, r⟩, hr⟩, hev, hv, _⟩ := hP (natToWord j) j hcost_le
    dsimp only at hv; subst hv
    unfold pSelfClockPred; rw [decodeWordProg_encodeWordProg, hev]
  intro B
  let m := J₀ + B.ceil.toNat + 2
  refine ⟨m, ?_⟩
  let stepL (acc : Bool × ℕ) (j : ℕ) : Bool × ℕ :=
    match pSelfClockPred e j with
    | none => acc
    | some pred => if (charPrefix L m).getD j false == pred then (acc.1, acc.2 + 1) else (false, acc.2)
  have hstL : ∀ k ≤ m,
      ((List.range k).foldl stepL (true, 0)).1 = true ∧
      k - J₀ ≤ ((List.range k).foldl stepL (true, 0)).2 := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      obtain ⟨h1, h2⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set prev := (List.range k).foldl stepL (true, 0)
      have hget : (charPrefix L m).getD k false = L (natToWord k) := by
        simpa [wordToNat_natToWord] using charPrefix_getD L m (natToWord k)
          (by rw [wordToNat_natToWord]; omega)
      change (stepL prev k).1 = true ∧ k + 1 - J₀ ≤ (stepL prev k).2
      dsimp only [stepL]
      cases hp : pSelfClockPred e k with
      | none =>
        refine ⟨h1, ?_⟩
        by_cases hkj : k < J₀
        · omega
        · rw [hJ₀ k (by omega)] at hp; cases hp
      | some pb =>
        have hpeq := hsound k pb hp
        simp only [hget, hpeq, beq_self_eq_true, ↓reduceIte]
        exact ⟨h1, by omega⟩
  obtain ⟨halive, hwins⟩ := hstL m (le_refl m)
  unfold pSelfClockMart; dsimp only
  rw [charPrefix_length]
  change B ≤ if ((List.range m).foldl stepL (true, 0)).1 then
    ((2 ^ ((List.range m).foldl stepL (true, 0)).2 : ℕ) : ℚ) else 0
  rw [halive]; simp only [↓reduceIte]
  have h1 : B ≤ (B.ceil.toNat : ℚ) := by
    have hle : B ≤ (B.ceil : ℚ) := Rat.le_ceil
    by_cases hneg : 0 ≤ B.ceil
    · have : (B.ceil.toNat : ℤ) = B.ceil := Int.toNat_of_nonneg hneg
      have : ((B.ceil.toNat : ℕ) : ℚ) = (B.ceil : ℚ) := by exact_mod_cast this
      linarith
    · have : (B.ceil : ℚ) ≤ 0 := by exact_mod_cast le_of_not_ge hneg
      have : (0 : ℚ) ≤ (B.ceil.toNat : ℚ) := Nat.cast_nonneg _
      linarith
  have hmJ : m - J₀ = B.ceil.toNat + 2 := by dsimp only [m]; omega
  have h2 : B.ceil.toNat ≤ 2 ^ ((List.range m).foldl stepL (true, 0)).2 :=
    le_trans (by omega) (nat_le_two_pow _)
  have h2q : (B.ceil.toNat : ℚ) ≤ ((2 ^ ((List.range m).foldl stepL (true, 0)).2 : ℕ) : ℚ) := by
    exact_mod_cast h2
  linarith

/-- `InP` also has `p₂`-measure zero. -/
theorem hasP2MeasureZero_inP : HasP2MeasureZero InP :=
  hasPMeasureZero_imp_hasP2MeasureZero hasPMeasureZero_inP

/-- Concrete inclusion `InNP ⊆ InEXP` via deterministic witness enumeration in `WordProg`. -/
theorem inNP_subset_inEXP {L : Lang} (hL : InNP L) : InEXP L := by
  classical
  rcases hL with ⟨v, c, k, cw, kw, hvof, hv_tot, hv_iff⟩
  let wLim (xVar : WordProg) := polyFuelProg cw kw (.unop .wordLen xVar)
  let loopBody : WordProg :=
    .ite (.var 1) (.constBool true)
      (.letIn (.unop .natToWord (.var 0))
        (.ite (.binop .natLe (.unop .wordLen (.var 0)) (wLim (.var 3)))
          (callPureProg v (polyFuelProg c k (.binop .natAdd (.unop .wordLen (.var 3)) (.unop .wordLen (.var 0))))
            (.binop .mkPair (.var 3) (.var 0)))
          (.constBool false)))
  let prog : WordProg := .foldNat (.unop .natPow2 (.unop .natSucc (wLim (.var 0)))) (.constBool false) loopBody
  have hof : prog.IsOracleFree :=
    ⟨polyFuelProg_isOracleFree _ _ trivial, trivial, ⟨trivial, trivial, trivial,
      ⟨⟨trivial, polyFuelProg_isOracleFree _ _ trivial⟩,
        callPureProg_isOracleFree _ (polyFuelProg_isOracleFree _ _ ⟨trivial, trivial⟩) ⟨trivial, trivial⟩,
        trivial⟩⟩⟩
  let Cv := valSize (.nat (encodeWordProg v)) + valSize (.nat c) + valSize (.nat cw) +
    k * (40 + 36 * k) + kw * (32 + 12 * kw) + 12 * (c + cw) + 128
  let Cexp := 5 * Cv + 2 * cw + (cw + 3) * (max k kw + 1) + 32
  refine ⟨prog, Cexp, kw + 2, hof, fun x => ?_⟩
  set n := x.length; set W := cw * (n + 1) ^ kw; set Ntot := 2 ^ (W + 1)
  have hW_all : ∀ w : Word, w.length ≤ W → wordToNat w < Ntot := fun w hw => by
    have hb := (wordToNat_bounds w).2
    have hp := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : w.length + 1 ≤ W + 1)
    dsimp only [Ntot]; omega
  let stepAcc : ℕ → Bool := fun i =>
    decide (∃ j < i, (natToWord j).length ≤ W ∧
      RunsIn (fun _ => false) v [.pair (.word x) (.word (natToWord j))] (.bool true)
        (c * (n + (natToWord j).length + 1) ^ k))
  have hend : stepAcc Ntot = L x := by
    apply Bool.eq_iff_iff.mpr; simp only [stepAcc, decide_eq_true_eq, hv_iff x]
    exact ⟨fun ⟨j, _, h1, h2⟩ => ⟨natToWord j, h1, h2⟩,
      fun ⟨w, h1, h2⟩ => ⟨wordToNat w, hW_all w h1, by simpa [natToWord_wordToNat] using h1,
        by simpa [natToWord_wordToNat] using h2⟩⟩
  set P := (n + W + 2) ^ (max k kw + 1)
  have h1P : 1 ≤ P := Nat.one_le_pow _ _ (by omega)
  have hnW2_P : n + W + 2 ≤ P :=
    le_trans (le_of_eq (pow_one _).symm) (Nat.pow_le_pow_right (by omega) (by omega))
  have hbody : ∀ j < Ntot,
      RunsIn (fun _ => false) loopBody [.nat j, .bool (stepAcc j), .word x]
        (.bool (stepAcc (j + 1))) (4 * Cv * P) := by
    intro j hj
    let envB : List Val := [.nat j, .bool (stepAcc j), .word x]
    have hv0 := runsIn_var (fun _ => false) envB 0
    have hv1 := runsIn_var (fun _ => false) envB 1
    simp only [envB, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some] at hv0 hv1
    by_cases hprev : stepAcc j = true
    · have hnext : stepAcc (j + 1) = true := by
        simp only [stepAcc, decide_eq_true_eq] at hprev ⊢
        rcases hprev with ⟨j', hj', h1, h2⟩; exact ⟨j', by omega, h1, h2⟩
      rw [hnext]
      have hget1 : envB.getD 1 (.nat 0) = .bool true := by simp [envB, hprev]
      have hv1T := runsIn_var (fun _ => false) envB 1
      rw [hget1] at hv1T
      refine runsIn_mono ?_ (runsIn_ite_true hv1T (runsIn_constBool (fun _ => false) envB true))
      have := valSize_bool true; have : 128 ≤ Cv := by dsimp only [Cv]; omega
      nlinarith
    · have hprevF : stepAcc j = false := Bool.eq_false_iff.mpr hprev
      have hget1 : envB.getD 1 (.nat 0) = .bool false := by simp [envB, hprevF]
      have hv1F := runsIn_var (fun _ => false) envB 1
      rw [hget1] at hv1F
      have hnw := runsIn_unop (op := .natToWord) hv0; simp only [evalUnaryOp] at hnw
      set w := natToWord j
      let env1 : List Val := .word w :: envB
      have h1v0 := runsIn_var (fun _ => false) env1 0
      have h1v3 := runsIn_var (fun _ => false) env1 3
      simp only [env1, envB, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some] at h1v0 h1v3
      have hwl0 := runsIn_unop (op := .wordLen) h1v0; simp only [evalUnaryOp] at hwl0
      have hwl3 := runsIn_unop (op := .wordLen) h1v3; simp only [evalUnaryOp] at hwl3
      have hvw_le : w.length ≤ W + 1 := by
        have h1 := natToWord_length_le_log2 j
        have h2 : Nat.log 2 (j + 1) ≤ W + 1 :=
          le_trans (Nat.log_mono_right (by omega : j + 1 ≤ 2 ^ (W + 1)))
            (by rw [Nat.log_pow (by omega : 1 < 2)])
        dsimp only [w]; omega
      have hvx : valSize (.word x) ≤ P := by simp [valSize]; dsimp only [n] at hnW2_P; omega
      have hvn : valSize (.nat x.length) ≤ P := by
        have := log2_le_self x.length; simp [valSize]; dsimp only [n] at hnW2_P; omega
      have hvw' : valSize (.word w) ≤ P := by simp [valSize]; omega
      have hvwl : valSize (.nat w.length) ≤ P := by have := log2_le_self w.length; simp [valSize]; omega
      have hlim_pf : RunsIn (fun _ => false) (wLim (.var 3)) env1 (.nat W)
          ((valSize (.nat cw) + kw * (8 + 3 * kw * 4 + 10) + cw * 4 + 10) * P) := by
        refine runsIn_mono ?_ (runsIn_polyFuelProg hwl3 cw kw)
        exact polyFuelProg_cost_le (n := x.length) (A := 4) h1P (by omega)
          (by dsimp only [n] at hnW2_P; omega)
          (le_trans (le_trans (Nat.pow_le_pow_left (by omega : x.length + 1 ≤ n + W + 2) kw)
            (Nat.pow_le_pow_right (by omega : 1 ≤ n + W + 2)
              (le_trans (le_max_right k kw) (Nat.le_succ _)))) (by omega : P ≤ 4 * P))
      have hcmp := runsIn_binop (op := .natLe) hwl0 hlim_pf; simp only [evalBinOp] at hcmp
      have hbr : RunsIn (fun _ => false)
          (.ite (.binop .natLe (.unop .wordLen (.var 0)) (wLim (.var 3)))
            (callPureProg v (polyFuelProg c k (.binop .natAdd (.unop .wordLen (.var 3)) (.unop .wordLen (.var 0))))
              (.binop .mkPair (.var 3) (.var 0))) (.constBool false))
          env1 (.bool (stepAcc (j + 1))) (2 * Cv * P) := by
        by_cases hwle : w.length ≤ W
        · obtain ⟨b, hvb_run⟩ := hv_tot x w
          have hnext : stepAcc (j + 1) = b := by
            apply Bool.eq_iff_iff.mpr
            change decide (∃ j' < j + 1, (natToWord j').length ≤ W ∧
              RunsIn (fun _ => false) v [.pair (.word x) (.word (natToWord j'))] (.bool true)
                (c * (n + (natToWord j').length + 1) ^ k)) = true ↔ b = true
            rw [decide_eq_true_eq]
            constructor
            · rintro ⟨j', hj', hjl, hjr⟩
              rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj') with hlt | rfl
              · have hbad : stepAcc j = true := decide_eq_true ⟨j', hlt, hjl, hjr⟩
                rw [hprevF] at hbad; cases hbad
              · obtain ⟨⟨⟨v1, _⟩, _⟩, he1, hv1', _⟩ := hjr _ (le_refl _)
                obtain ⟨⟨⟨v2, _⟩, _⟩, he2, hv2', _⟩ := hvb_run _ (le_refl _)
                dsimp only at hv1' hv2'; subst hv1' hv2'
                exact (Val.bool.inj (evalProgAux_unique he1 he2)).symm
            · intro hb; subst hb; exact ⟨j, by omega, hwle, hvb_run⟩
          have hadd := runsIn_binop (op := .natAdd) hwl3 hwl0; simp only [evalBinOp] at hadd
          have hpow : (x.length + w.length + 1) ^ k ≤ P :=
            le_trans (Nat.pow_le_pow_left (by omega : x.length + w.length + 1 ≤ n + W + 2) k)
              (Nat.pow_le_pow_right (by omega : 1 ≤ n + W + 2)
                (le_trans (le_max_left k kw) (Nat.le_succ _)))
          have hpfv : RunsIn (fun _ => false)
              (polyFuelProg c k (.binop .natAdd (.unop .wordLen (.var 3)) (.unop .wordLen (.var 0))))
              env1 (.nat (c * (x.length + w.length + 1) ^ k))
              ((valSize (.nat c) + k * (20 + 3 * k * 10 + 10) + c * 10 + 10) * P) := by
            refine runsIn_mono ?_ (runsIn_polyFuelProg hadd c k)
            have hvnw : valSize (.nat (x.length + w.length)) ≤ P := by
              have := log2_le_self (x.length + w.length); simp [valSize]; dsimp only [n] at hnW2_P; omega
            have hcn_le : (valSize (.word x) + 1 + valSize (.nat x.length) + 1) +
                (valSize (.word w) + 1 + valSize (.nat w.length) + 1) +
                valSize (.nat (x.length + w.length)) + 1 ≤ 10 * P := by omega
            exact polyFuelProg_cost_le (n := x.length + w.length) (A := 10) h1P
              (by dsimp only [n] at hnW2_P; omega) hcn_le (le_trans hpow (by omega : P ≤ 10 * P))
          have hpair := runsIn_binop (op := .mkPair) h1v3 h1v0; simp only [evalBinOp] at hpair
          rw [hnext]
          refine runsIn_mono ?_ (runsIn_ite_true (by simpa [hwle] using hcmp)
            (runsIn_callPureProg hpfv hpair hvb_run))
          have hvp : valSize (.pair (.word x) (.word w)) ≤ 3 * P := by rw [valSize_pair]; omega
          have hcf : c * (x.length + w.length + 1) ^ k ≤ c * P := Nat.mul_le_mul_left c hpow
          have := valSize_bool b; have := valSize_bool true; have := valSize_bool (decide (w.length ≤ W))
          have hvpb : valSize (.pair (.bool true) (.bool b)) = 3 := by
            rw [valSize_pair, valSize_bool, valSize_bool]
          have hpe : valSize (.nat (encodeWordProg v)) ≤
              valSize (.nat (encodeWordProg v)) * P := Nat.le_mul_of_pos_right _ h1P
          have hCv_ge :
              (valSize (.nat cw) + kw * (8 + 3 * kw * 4 + 10) + cw * 4 + 10) * P +
              (valSize (.nat c) + k * (20 + 3 * k * 10 + 10) + c * 10 + 10) * P +
              valSize (.nat (encodeWordProg v)) * P + c * P + 16 * P ≤ 2 * Cv * P := by
            have : valSize (.nat cw) + kw * (8 + 3 * kw * 4 + 10) + cw * 4 + 10 +
                (valSize (.nat c) + k * (20 + 3 * k * 10 + 10) + c * 10 + 10) +
                valSize (.nat (encodeWordProg v)) + c + 16 ≤ 2 * Cv := by dsimp only [Cv]; ring_nf; omega
            calc _ = _ * P := by ring
              _ ≤ 2 * Cv * P := Nat.mul_le_mul_right P this
          omega
        · have hnext : stepAcc (j + 1) = false := by
            apply Bool.eq_false_iff.mpr
            change ¬(decide (∃ j' < j + 1, (natToWord j').length ≤ W ∧
              RunsIn (fun _ => false) v [.pair (.word x) (.word (natToWord j'))] (.bool true)
                (c * (n + (natToWord j').length + 1) ^ k)) = true)
            rw [decide_eq_true_eq]
            rintro ⟨j', hj', hjl, hjr⟩
            rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj') with hlt | rfl
            · have hbad : stepAcc j = true := decide_eq_true ⟨j', hlt, hjl, hjr⟩
              rw [hprevF] at hbad; cases hbad
            · exact hwle hjl
          rw [hnext]
          refine runsIn_mono ?_ (runsIn_ite_false (by simpa [hwle] using hcmp)
            (runsIn_constBool (fun _ => false) env1 false))
          have := valSize_bool (decide (w.length ≤ W)); have := valSize_bool false
          have hCv_ge : (valSize (.nat cw) + kw * (8 + 3 * kw * 4 + 10) + cw * 4 + 10) * P +
              16 * P ≤ 2 * Cv * P := by
            have : valSize (.nat cw) + kw * (8 + 3 * kw * 4 + 10) + cw * 4 + 10 + 16 ≤ 2 * Cv := by
              dsimp only [Cv]; ring_nf; omega
            calc _ = _ * P := by ring
              _ ≤ 2 * Cv * P := Nat.mul_le_mul_right P this
          omega
      refine runsIn_mono ?_ (runsIn_ite_false hv1F (runsIn_letIn hnw hbr))
      have hvj : valSize (.nat j) ≤ P := by
        have : Nat.log 2 j ≤ W + 1 :=
          le_trans (Nat.log_mono_right (by omega : j ≤ 2 ^ (W + 1)))
            (by rw [Nat.log_pow (by omega : 1 < 2)])
        simp [valSize]; omega
      have := valSize_bool false
      have : 16 * P ≤ Cv * P := Nat.mul_le_mul_right P (by dsimp only [Cv]; omega)
      have h4C : 4 * Cv * P = 2 * Cv * P + Cv * P + Cv * P := by ring
      omega
  have hv0 := runsIn_var0 (fun _ => false) (.word x) []
  have hwl := runsIn_unop (op := .wordLen) hv0; simp only [evalUnaryOp] at hwl
  have hW_pf : RunsIn (fun _ => false) (wLim (.var 0)) [.word x] (.nat W)
      ((valSize (.nat cw) + kw * (8 + 3 * kw * 4 + 10) + cw * 4 + 10) * P) := by
    refine runsIn_mono ?_ (runsIn_polyFuelProg hwl cw kw)
    have hvx : valSize (.word x) ≤ P := by simp [valSize]; omega
    have hvn : valSize (.nat x.length) ≤ P := by have := log2_le_self x.length; simp [valSize]; omega
    exact polyFuelProg_cost_le (n := x.length) (A := 4) h1P (by omega) (by omega)
      (le_trans (le_trans (Nat.pow_le_pow_left (by omega : x.length + 1 ≤ n + W + 2) kw)
        (Nat.pow_le_pow_right (by omega : 1 ≤ n + W + 2)
          (le_trans (le_max_right k kw) (Nat.le_succ _)))) (by omega : P ≤ 4 * P))
  have hW1 := runsIn_unop (op := .natSucc) hW_pf; simp only [evalUnaryOp] at hW1
  have hpow2 := runsIn_unop (op := .natPow2) hW1; simp only [evalUnaryOp] at hpow2
  have hfd := runsIn_foldNat_inv (fun i => .bool (stepAcc i)) hpow2
    (by simpa [stepAcc] using runsIn_constBool (fun _ => false) [.word x] false) hbody
  rw [hend] at hfd
  refine runsIn_mono ?_ hfd
  have hvW1 : valSize (.nat (W + 1)) ≤ P := by have := log2_le_self (W + 1); simp [valSize]; omega
  have hvN : valSize (.nat Ntot) ≤ P := by
    dsimp only [Ntot]; simp [valSize, Nat.log_pow (by omega : 1 < 2)]; omega
  have := valSize_bool false
  have hCv_ge : (valSize (.nat cw) + kw * (8 + 3 * kw * 4 + 10) + cw * 4 + 10) * P ≤ Cv * P := by
    have : valSize (.nat cw) + kw * (8 + 3 * kw * 4 + 10) + cw * 4 + 10 ≤ Cv := by
      dsimp only [Cv]; ring_nf; omega
    exact Nat.mul_le_mul_right P this
  have hN1 : 1 ≤ Ntot := Nat.one_le_two_pow
  have hmul : Ntot * (4 * Cv * P + 1) ≤ (4 * Cv + 1) * Ntot * P := by
    have : 4 * Cv * P + 1 ≤ (4 * Cv + 1) * P := by
      have : (4 * Cv + 1) * P = 4 * Cv * P + P := by ring
      omega
    calc Ntot * (4 * Cv * P + 1) ≤ Ntot * ((4 * Cv + 1) * P) := Nat.mul_le_mul_left _ this
      _ = (4 * Cv + 1) * Ntot * P := by ring
  have hP_le : P ≤ 2 ^ ((cw + 3) * (max k kw + 1) * (n + 1) ^ (kw + 1)) := by
    have h1 : n + W + 2 ≤ (cw + 3) * (n + 1) ^ (kw + 1) := by
      have hn1 : n + 1 ≤ (n + 1) ^ (kw + 1) :=
        le_trans (le_of_eq (pow_one _).symm) (Nat.pow_le_pow_right (by omega) (by omega))
      have hkw : (n + 1) ^ kw ≤ (n + 1) ^ (kw + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hW' : W ≤ cw * (n + 1) ^ (kw + 1) := Nat.mul_le_mul_left cw hkw
      have h1' : 1 ≤ (n + 1) ^ (kw + 1) := Nat.one_le_pow _ _ (by omega)
      have : (cw + 3) * (n + 1) ^ (kw + 1) = cw * (n + 1) ^ (kw + 1) + 3 * (n + 1) ^ (kw + 1) := by ring
      omega
    have h2 : n + W + 2 ≤ 2 ^ ((cw + 3) * (n + 1) ^ (kw + 1)) := le_trans h1 (nat_le_two_pow _)
    calc P ≤ (2 ^ ((cw + 3) * (n + 1) ^ (kw + 1))) ^ (max k kw + 1) := Nat.pow_le_pow_left h2 _
      _ = 2 ^ ((cw + 3) * (n + 1) ^ (kw + 1) * (max k kw + 1)) := (pow_mul 2 _ _).symm
      _ = 2 ^ ((cw + 3) * (max k kw + 1) * (n + 1) ^ (kw + 1)) := by ring_nf
  have hraw : (5 * Cv + 16) * (Ntot * P) ≤ 2 ^ (Cexp * (n + 1) ^ (kw + 2)) := by
    have hC2 : 5 * Cv + 16 ≤ 2 ^ (5 * Cv + 16) := nat_le_two_pow _
    have h1p : 1 ≤ (n + 1) ^ (kw + 2) := Nat.one_le_pow _ _ (by omega)
    have hkw1 : (n + 1) ^ (kw + 1) ≤ (n + 1) ^ (kw + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have hkw0 : (n + 1) ^ kw ≤ (n + 1) ^ (kw + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    calc (5 * Cv + 16) * (Ntot * P)
        ≤ 2 ^ (5 * Cv + 16) * (2 ^ (W + 1) * 2 ^ ((cw + 3) * (max k kw + 1) * (n + 1) ^ (kw + 1))) :=
          Nat.mul_le_mul hC2 (Nat.mul_le_mul_left _ hP_le)
      _ = 2 ^ (5 * Cv + 16 + (W + 1) + (cw + 3) * (max k kw + 1) * (n + 1) ^ (kw + 1)) := by
          rw [← pow_add, ← pow_add]; ring_nf
      _ ≤ 2 ^ (Cexp * (n + 1) ^ (kw + 2)) := Nat.pow_le_pow_right (by omega) (by
          have hW' : W + 1 ≤ (cw + 1) * (n + 1) ^ (kw + 2) := by
            have := Nat.mul_le_mul_left cw hkw0
            have : (cw + 1) * (n + 1) ^ (kw + 2) = cw * (n + 1) ^ (kw + 2) + (n + 1) ^ (kw + 2) := by ring
            omega
          have hP' : (cw + 3) * (max k kw + 1) * (n + 1) ^ (kw + 1) ≤
              (cw + 3) * (max k kw + 1) * (n + 1) ^ (kw + 2) := Nat.mul_le_mul_left _ hkw1
          have hC' : 5 * Cv + 16 ≤ (5 * Cv + 16) * (n + 1) ^ (kw + 2) :=
            Nat.le_mul_of_pos_right _ h1p
          have hsp : Cexp * (n + 1) ^ (kw + 2) =
              (5 * Cv + 16) * (n + 1) ^ (kw + 2) + (cw + 1) * (n + 1) ^ (kw + 2) +
              (cw + 3) * (max k kw + 1) * (n + 1) ^ (kw + 2) + (cw + 15) * (n + 1) ^ (kw + 2) := by
            dsimp only [Cexp]; ring
          linarith [hW', hP', hC', hsp])
  have hP_NP : P ≤ Ntot * P := Nat.le_mul_of_pos_left P hN1
  have hsplit : (5 * Cv + 16) * (Ntot * P) =
      (4 * Cv + 1) * Ntot * P + Cv * (Ntot * P) + 15 * (Ntot * P) := by ring
  have hCvP : Cv * P ≤ Cv * (Ntot * P) := Nat.mul_le_mul_left Cv hP_NP
  dsimp only [Ntot] at hmul hraw hP_NP hsplit hCvP hvN
  linarith [hraw, hmul, hCv_ge, hvW1, hvN, hP_NP, hsplit, hCvP, h1P]

end PNP.BvM99ClassMeasureAndBucketCore
