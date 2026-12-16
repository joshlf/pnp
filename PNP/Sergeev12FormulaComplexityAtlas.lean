/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Sergeev12FormulaEncoderCore
import PNP.Sergeev12WeightedCSAConstructionCore
import PNP.Sergeev12UpperBoundTheorem
import PNP.FMP82SymmetricFormulaLBTheorem

/-!
# Sergeev (2012) Formula Complexity Atlas

Unified constructive atlas for I. S. Sergeev, *Upper bounds for the formula size of the majority function*
(`arXiv:1208.3874`, 2012; *Russian Math.* 2014), with zero external library imports (`ℚ` / `ℤ` / `ℕ` only):

1. **Exact Encoders & Part A Certificates:** Conservative `B_2` (`M_3`, `(15, 6)`) and `B_0` (`M_4`, `(17, 6)`)
   encoders together with all five certified `Part A` root inequalities (`M_3`, `M_4`, `Eq. (2)`, `SFA_5`, `SFA_7`).
2. **Printed-Errata Refutations:** Concrete counterexamples and failure counts (`16/32` for omitted overline in `MDFA`,
   strict direction reversal in the printed `Eq. (2)` exponent comparison at `α = 2.906`, and `64/128` for the
   spurious overline in printed `SFA_7`).
3. **All Thirteen Constructive Upper Bounds:** `SYM_n` over `B_2` (`O(n^{3.23})`) and `B_0` (`O(n^{4.82})`), plus
   `C_n`, `TH_k^n`, `MAJ_n`, and `MULT_n` over `B_2` (`O(n^{3.06})`, `O(n^{4.06})`) and `B_0` (`O(n^{4.55})`,
   `O(n^{4.54})`, `O(n^{5.54})`).
4. **Two-Sided Bounds & Separations (`FMP82` Contrast):** Jointly pairs Sergeev's constructive upper bounds with
   Khrapchenko/FMP82 `B_2` lower bounds, exact small-`n` sizes, the symmetric-function dichotomy, and linear-size
   circuit vs. superlinear formula separations for `MAJ_n`.
-/

namespace PNP.Sergeev12FormulaComplexityAtlas

open PNP.FMP82FullBasisFormulaCore PNP.FMP82SymmetricFormulaLBTheorem
open PNP.Sergeev12FormulaEncoderCore PNP.Sergeev12WeightedCSAConstructionCore PNP.Sergeev12UpperBoundTheorem

/-- Verified conservative encoders (`b2CSA15to6`, `b0CSA17to6`) and all five `Part A` root certifications
(`eq2`, `sfa5`, `sfa7`, `m3`, `m4`). -/
theorem sergeev12_encoder_and_root_certs :
    (∀ x : Fin 15 → Bool,
      finSum (fun r : Fin 6 => 2 ^ m3OutSig r * ((b2CSA15to6 r).eval x).toNat) =
        finSum (fun i : Fin 15 => 2 ^ m3InSig i * (x i).toNat)) ∧
    (∀ x : Fin 17 → Bool,
      finSum (fun r : Fin 6 => 2 ^ m4OutSig r * ((b0CSA17to6 r).eval x).toNat) =
        finSum (fun i : Fin 17 => (x i).toNat)) ∧
    (((50001 : Rat) / 50000) ^ 59 ≤ ((125000819439 : Rat) / 125000000000) ^ 180) ∧
    (((20001 : Rat) / 20000) ^ 130 ≤ ((500005499047 : Rat) / 500000000000) ^ 591) ∧
    (((2001 : Rat) / 2000) ^ 54 ≤ ((100011018261 : Rat) / 100000000000) ^ 245) ∧
    (((1001 : Rat) / 1000) ^ 61 ≤ ((1000448405801 : Rat) / 1000000000000) ^ 136 ∧
      ((1364648514799 : Rat) / 1000000000000) ^ 136 ≤ (2 : Rat) ^ 61) ∧
    (((501 : Rat) / 500) ^ 61 ≤ ((500261609537 : Rat) / 500000000000) ^ 233 ∧
      ((1198975829307 : Rat) / 1000000000000) ^ 233 ≤ (2 : Rat) ^ 61) :=
  ⟨b2CSA15to6_spec, b0CSA17to6_spec, eq2_root_59_180_cert, sfa5_root_130_591_cert, sfa7_root_54_245_cert,
    m3_root_61_136_cert, m4_root_61_233_cert⟩

/-- Machine-checked refutations of the three minor printed-paper discrepancies in Sergeev (2012):
the omitted overline in `MDFA` (`16/32` inputs fail), the reversed `Eq. (2)` exponent comparison at `α = 2.906`,
and the spurious overline in `SFA_7` (`64/128` inputs fail). -/
theorem sergeev12_errata_refutations :
    (let env := fnOfList false [true, false, false, false, true]
     let c := (mdfaB2 0).eval env
     let b := (mdfaB2 1).eval env
     let abLit := mdfaLiteralNoBarAB.eval env
     2 * ((xor abLit b).toNat + b.toNat) + c.toNat ≠ 1 + 0 + 0 + 1 + 0 ∧
     List.countP (fun m : Fin 32 =>
       let b0 := m.val % 2 == 1
       let b1 := m.val / 2 % 2 == 1
       let b2 := m.val / 4 % 2 == 1
       let b3 := m.val / 8 % 2 == 1
       let b4 := m.val / 16 % 2 == 1
       let e := fnOfList false [b0, b2, xor b1 b2, b4, xor b3 b4]
       let c' := (mdfaB2 0).eval e
       let b' := (mdfaB2 1).eval e
       let a' := xor (mdfaLiteralNoBarAB.eval e) b'
       2 * (a'.toNat + b'.toNat) + c'.toNat != b0.toNat + b1.toNat + b2.toNat + b3.toNat + b4.toNat)
       (List.finRange 32) = 16) ∧
    (let α : Rat := 2906 / 1000
     let u1 : Rat := 1 + (2 + α)
     let u2 : Rat := 1 + (2 + α)
     let a1Print : Rat := α ^ 2 + α ^ 2 + α ^ 3 + (2 + 1 / α)
     let a2Print : Rat := α ^ 2 + (3 + 2 / α)
     let a1True : Rat := 2 / α + 2 / α + 3 / α + (2 + 1 / α)
     let a2True : Rat := 2 / α + (3 + 2 / α)
     (u1 < a1Print ∧ u2 < a2Print ∧ u1 ^ 59 < a1Print ^ 59 ∧ u2 ^ 59 < a2Print ^ 59) ∧
     (a1True < u1 ∧ a2True < u2 ∧ a1True ^ 59 < u1 ^ 59 ∧ a2True ^ 59 < u2 ^ 59)) ∧
    ((let env := fnOfList false [false, true, true, false, false, true, true, false, false]
      sfa7PrintedQ1Xor.eval env ≠ xor ((sfa7B0 1).eval env) (xor ((sfa7B0 2).eval env) ((sfa7B0 3).eval env))) ∧
     List.countP (fun m : Fin 128 =>
       let b0 := m.val % 2 == 1
       let b1 := m.val / 2 % 2 == 1
       let b2 := m.val / 4 % 2 == 1
       let b3 := m.val / 8 % 2 == 1
       let b4 := m.val / 16 % 2 == 1
       let b5 := m.val / 32 % 2 == 1
       let b6 := m.val / 64 % 2 == 1
       let w1 := b1.toNat + b2.toNat + b3.toNat
       let w2 := b4.toNat + b5.toNat + b6.toNat
       let env := fnOfList false [b0, decide (1 ≤ w1), decide (2 ≤ w1), decide (3 ≤ w1), xor b1 (xor b2 b3),
         decide (1 ≤ w2), decide (2 ≤ w2), decide (3 ≤ w2), xor b4 (xor b5 b6)]
       sfa7PrintedQ1Xor.eval env != xor ((sfa7B0 1).eval env) (xor ((sfa7B0 2).eval env) ((sfa7B0 3).eval env)))
       (List.finRange 128) = 64) :=
  ⟨mdfa_omitted_overline_refutation, eq2_printed_alpha_pow_refutation, sfa7_spurious_overline_refutation⟩

/-- Bundle of all thirteen constructive formula-size upper bounds proved via `m3CSA`, `m4CSA`,
`eq2CSA`, `sfa5CSA`, and `sfa7CSA` (`SYM_n`, `C_n`, `TH_k^n`, `MAJ_n`, and `MULT_n`). -/
theorem sergeev12_csa_schedules_and_upper_bounds :
    (m3CSA.inN = 15 ∧ m3CSA.outN = 6 ∧ m4CSA.inN = 17 ∧ m4CSA.outN = 6 ∧
      eq2CSA.L0 = 34804 ∧ sfa5CSA.L0 = 19187 ∧ sfa7CSA.L0 = 9325) ∧
    (∃ C : Nat, ∀ (n : Nat) (σ : Fin (n + 1) → Bool), ∃ φ : B2Form n,
      φ.eval = evalSym σ ∧ φ.leafSize ^ 61 ≤ C * n ^ 197 ∧ φ.leafSize ^ 100 ≤ C * n ^ 323) ∧
    (∃ C : Nat, ∀ (n : Nat) (σ : Fin (n + 1) → Bool), ∃ φ : B0Form n,
      φ.eval = evalSym σ ∧ φ.leafSize ^ 61 ≤ C * n ^ 294 ∧ φ.leafSize ^ 50 ≤ C * n ^ 241) ∧
    (∃ C : Nat, ∀ n j : Nat, ∃ φ : B2Form n, φ.eval = countingBitFn n j ∧ φ.leafSize ^ 50 ≤ C * n ^ 153) ∧
    (∃ C : Nat, ∀ n t : Nat, ∃ φ : B2Form n, φ.eval = thFn n t ∧ φ.leafSize ^ 50 ≤ C * n ^ 153) ∧
    (∃ C : Nat, ∀ n : Nat, ∃ φ : B2Form n, φ.eval = majFn n ∧ φ.leafSize ^ 50 ≤ C * n ^ 153) ∧
    (∃ C : Nat, ∀ n j : Nat, j < 2 * n →
      ∃ φ : B2Form (2 * n), φ.eval = multBitFn n j ∧ φ.leafSize ^ 50 ≤ C * n ^ 203) ∧
    (∃ C : Nat, ∀ n j : Nat, ∃ φ : B0Form n, φ.eval = countingBitFn n j ∧ φ.leafSize ^ 100 ≤ C * n ^ 455) ∧
    (∃ C : Nat, ∀ n t : Nat, ∃ φ : B0Form n, φ.eval = thFn n t ∧ φ.leafSize ^ 100 ≤ C * n ^ 455) ∧
    (∃ C : Nat, ∀ n : Nat, ∃ φ : B0Form n, φ.eval = majFn n ∧ φ.leafSize ^ 100 ≤ C * n ^ 455) ∧
    (∃ C : Nat, ∀ n j : Nat, ∃ φ : B0Form n, φ.eval = countingBitFn n j ∧ φ.leafSize ^ 50 ≤ C * n ^ 227) ∧
    (∃ C : Nat, ∀ n t : Nat, ∃ φ : B0Form n, φ.eval = thFn n t ∧ φ.leafSize ^ 50 ≤ C * n ^ 227) ∧
    (∃ C : Nat, ∀ n : Nat, ∃ φ : B0Form n, φ.eval = majFn n ∧ φ.leafSize ^ 50 ≤ C * n ^ 227) ∧
    (∃ C : Nat, ∀ n j : Nat, j < 2 * n →
      ∃ φ : B0Form (2 * n), φ.eval = multBitFn n j ∧ φ.leafSize ^ 50 ≤ C * n ^ 277) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, sergeev12_sym_b2_upper, sergeev12_sym_b0_upper,
    sergeev12_cn_b2_upper, sergeev12_th_b2_upper, sergeev12_maj_b2_upper, sergeev12_mult_b2_upper,
    sergeev12_cn_b0_sfa5_upper, sergeev12_th_b0_sfa5_upper, sergeev12_maj_b0_sfa5_upper,
    sergeev12_cn_b0_sfa7_upper, sergeev12_th_b0_sfa7_upper, sergeev12_maj_b0_sfa7_upper, sergeev12_mult_b0_upper⟩

/-- Two-sided asymptotic and concrete bounds for `MAJ_n`: combines Sergeev's constructive upper bounds
(`O(n^{3.06})` over `B_2` and `O(n^{4.54})` over `B_0`) with the FMP82 `Ω(n log n)` superlinear `B_2`
formula lower bound and constructs explicit `B_2`-formulas witnessing both sides simultaneously. -/
theorem sergeev12_vs_fmp82_majority_bounds :
    (∀ (n : Nat) (φ : B2Form n), φ.eval = majFn n → n * Nat.log2 n ≤ 12 * φ.leafSize) ∧
    (∀ C : Nat, ∃ N : Nat, ∀ n ≥ N, ∀ φ : B2Form n, φ.eval = majFn n → C * n < φ.leafSize) ∧
    (∃ C : Nat, ∀ K : Nat, ∃ N : Nat, ∀ n ≥ N, ∃ φ : B2Form n,
      φ.eval = majFn n ∧ K * n < φ.leafSize ∧ φ.leafSize ^ 50 ≤ C * n ^ 153) ∧
    (∃ C2 C0 : Nat, ∀ n : Nat,
      (∃ φ2 : B2Form n, φ2.eval = majFn n ∧ φ2.leafSize ^ 50 ≤ C2 * n ^ 153) ∧
      (∃ φ0 : B0Form n, φ0.eval = majFn n ∧ φ0.leafSize ^ 50 ≤ C0 * n ^ 227)) := by
  rcases sergeev12_maj_b2_upper with ⟨C2, hC2⟩
  rcases sergeev12_maj_b0_sfa7_upper with ⟨C0, hC0⟩
  refine ⟨fmp82_majority_b2_formula_lb, fmp82_majority_b2_superlinear,
    ⟨C2, fun K => let ⟨N, hN⟩ := fmp82_majority_b2_superlinear K
      ⟨N, fun n hn => let ⟨φ, hev, hup⟩ := hC2 n; ⟨φ, hev, hN n hn φ hev, hup⟩⟩⟩,
    ⟨C2, C0, fun n => ⟨hC2 n, hC0 n⟩⟩⟩

/-- Combined `B_2` circuit vs. formula separation and upper-bound witness for `MAJ_n`: linear-size
circuits `(majB2Circuit n).size ≤ 25 * n + 10` sit strictly below every `B_2` formula by an arbitrary
factor `c`, while constructive `Eq. (2)` formulas remain bounded by `φ.leafSize ^ 50 ≤ C * n ^ 153`. -/
theorem sergeev12_circuit_vs_formula_maj_sandwich :
    ∃ C : Nat, ∀ c : Nat, ∃ N : Nat, ∀ n ≥ N,
      (majB2Circuit n).WellFormed ∧
      (∀ x : Fin n → Bool, (majB2Circuit n).eval x = majFn n x) ∧
      (majB2Circuit n).size ≤ 25 * n + 10 ∧
      ∃ φ : B2Form n, φ.eval = majFn n ∧ c * (majB2Circuit n).size < φ.leafSize ∧ φ.leafSize ^ 50 ≤ C * n ^ 153 := by
  rcases sergeev12_maj_b2_upper with ⟨C, hC⟩
  refine ⟨C, fun c => ?_⟩
  rcases fmp82_b2_circuit_vs_formula_maj_separation c with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  rcases hN n hn with ⟨hwf, hevc, hsz, hlb⟩
  rcases hC n with ⟨φ, hevf, hup⟩
  exact ⟨hwf, hevc, hsz, φ, hevf, hlb φ (fun x => congrFun hevf x), hup⟩

/-- Complete formula complexity atlas bundling Sergeev's (2012) constructive `B_2`/`B_0` encoders,
`Part A` certificates, errata refutations, all thirteen upper bounds, and FMP82 lower-bound,
dichotomy, exact small-`n`, and circuit-vs.-formula results. -/
structure Sergeev12FormulaPackage : Prop where
  -- Exact `(15, 6)` `B_2` and `(17, 6)` `B_0` CSA encoder specifications and five `Part A` root certs.
  encoders_and_roots :
    (∀ x : Fin 15 → Bool,
      finSum (fun r : Fin 6 => 2 ^ m3OutSig r * ((b2CSA15to6 r).eval x).toNat) =
        finSum (fun i : Fin 15 => 2 ^ m3InSig i * (x i).toNat)) ∧
    (∀ x : Fin 17 → Bool,
      finSum (fun r : Fin 6 => 2 ^ m4OutSig r * ((b0CSA17to6 r).eval x).toNat) =
        finSum (fun i : Fin 17 => (x i).toNat)) ∧
    (((50001 : Rat) / 50000) ^ 59 ≤ ((125000819439 : Rat) / 125000000000) ^ 180) ∧
    (((20001 : Rat) / 20000) ^ 130 ≤ ((500005499047 : Rat) / 500000000000) ^ 591) ∧
    (((2001 : Rat) / 2000) ^ 54 ≤ ((100011018261 : Rat) / 100000000000) ^ 245) ∧
    (((1001 : Rat) / 1000) ^ 61 ≤ ((1000448405801 : Rat) / 1000000000000) ^ 136 ∧
      ((1364648514799 : Rat) / 1000000000000) ^ 136 ≤ (2 : Rat) ^ 61) ∧
    (((501 : Rat) / 500) ^ 61 ≤ ((500261609537 : Rat) / 500000000000) ^ 233 ∧
      ((1198975829307 : Rat) / 1000000000000) ^ 233 ≤ (2 : Rat) ^ 61)
  -- Verified printed-paper errata counterexamples.
  errata_witnesses :
    (∃ env : Fin 5 → Bool, let c := (mdfaB2 0).eval env; let b := (mdfaB2 1).eval env
     2 * ((xor (mdfaLiteralNoBarAB.eval env) b).toNat + b.toNat) + c.toNat ≠
       (env 0).toNat + (env 1).toNat + (env 2).toNat + (env 3).toNat + (env 4).toNat) ∧
    (let α : Rat := 2906 / 1000
     let u1 : Rat := 1 + (2 + α)
     let a1Print : Rat := α ^ 2 + α ^ 2 + α ^ 3 + (2 + 1 / α)
     let a1True : Rat := 2 / α + 2 / α + 3 / α + (2 + 1 / α)
     u1 ^ 59 < a1Print ^ 59 ∧ a1True ^ 59 < u1 ^ 59) ∧
    (∃ env : Fin 9 → Bool,
      sfa7PrintedQ1Xor.eval env ≠ xor ((sfa7B0 1).eval env) (xor ((sfa7B0 2).eval env) ((sfa7B0 3).eval env)))
  -- Constructive polynomial upper bounds for `SYM_n` (`B_2`, `B_0`), `C_n`, `TH_k^n`, `MAJ_n`, and `MULT_n`.
  sym_b2_upper : ∃ C : Nat, ∀ (n : Nat) (σ : Fin (n + 1) → Bool), ∃ φ : B2Form n,
    φ.eval = evalSym σ ∧ φ.leafSize ^ 61 ≤ C * n ^ 197 ∧ φ.leafSize ^ 100 ≤ C * n ^ 323
  sym_b0_upper : ∃ C : Nat, ∀ (n : Nat) (σ : Fin (n + 1) → Bool), ∃ φ : B0Form n,
    φ.eval = evalSym σ ∧ φ.leafSize ^ 61 ≤ C * n ^ 294 ∧ φ.leafSize ^ 50 ≤ C * n ^ 241
  maj_b2_upper : ∃ C : Nat, ∀ n : Nat, ∃ φ : B2Form n, φ.eval = majFn n ∧ φ.leafSize ^ 50 ≤ C * n ^ 153
  mult_b2_upper : ∃ C : Nat, ∀ n j : Nat, j < 2 * n →
    ∃ φ : B2Form (2 * n), φ.eval = multBitFn n j ∧ φ.leafSize ^ 50 ≤ C * n ^ 203
  maj_b0_sfa5_upper : ∃ C : Nat, ∀ n : Nat, ∃ φ : B0Form n, φ.eval = majFn n ∧ φ.leafSize ^ 100 ≤ C * n ^ 455
  maj_b0_sfa7_upper : ∃ C : Nat, ∀ n : Nat, ∃ φ : B0Form n, φ.eval = majFn n ∧ φ.leafSize ^ 50 ≤ C * n ^ 227
  mult_b0_upper : ∃ C : Nat, ∀ n j : Nat, j < 2 * n →
    ∃ φ : B0Form (2 * n), φ.eval = multBitFn n j ∧ φ.leafSize ^ 50 ≤ C * n ^ 277
  -- Two-sided `MAJ_n` sandwich combining `Eq. (2)` upper bounds and FMP82 `Ω(n log n)` lower bounds.
  maj_two_sided : ∃ C : Nat, ∀ K : Nat, ∃ N : Nat, ∀ n ≥ N, ∃ φ : B2Form n,
    φ.eval = majFn n ∧ K * n < φ.leafSize ∧ φ.leafSize ^ 50 ≤ C * n ^ 153
  -- Linear `B_2` circuit upper bound vs. superlinear formula lower bound and `Eq. (2)` formula upper bound.
  circuit_vs_formula : ∃ C : Nat, ∀ c : Nat, ∃ N : Nat, ∀ n ≥ N,
    (majB2Circuit n).WellFormed ∧ (∀ x : Fin n → Bool, (majB2Circuit n).eval x = majFn n x) ∧
    (majB2Circuit n).size ≤ 25 * n + 10 ∧
    ∃ φ : B2Form n, φ.eval = majFn n ∧ c * (majB2Circuit n).size < φ.leafSize ∧ φ.leafSize ^ 50 ≤ C * n ^ 153
  -- FMP82 `B_2` symmetric-function dichotomy (`O(n)` on period-2 spectra vs. `Ω(r log r)` outside).
  sym_dichotomy : ∀ {n : Nat} (σ : Fin (n + 1) → Bool),
    (IsPeriod2 σ → HasB2FormulaSizeLe (evalSym σ) n) ∧
    (IsInteriorPeriod2 σ → HasB2FormulaSizeLe (evalSym σ) (3 * n)) ∧
    (∀ (w : Nat) (hw : w + 2 ≤ n), σ ⟨w, by omega⟩ ≠ σ ⟨w + 2, by omega⟩ → ∀ φ : B2Form n, φ.eval = evalSym σ →
      let r := min (w + 1) (n - w - 1); (2 * r) * Nat.log2 (2 * r) ≤ 12 * φ.leafSize)
  -- Exact small-`n` `B_2` formula complexities `L_{B2}(MAJ_3) = 5` and `L_{B2}(PARITY_4) = 4`.
  exact_small_sizes : IsMinB2FormulaSize (majFn 3) 5 ∧ IsMinB2FormulaSize (parityFn 4) 4
  -- Linear-vs-superlinear `B_2` separations of parity against majority and `MOD_3`.
  parity_separations :
    ((∀ n : Nat, IsMinB2FormulaSize (parityFn n) n) ∧
      (∀ (n : Nat) (φ : B2Form n), φ.eval = majFn n → n * Nat.log2 n ≤ 12 * φ.leafSize) ∧
      ∀ C : Nat, ∃ N : Nat, ∀ n ≥ N,
        HasB2FormulaSizeLe (parityFn n) n ∧ ∀ φ : B2Form n, φ.eval = majFn n → C * n < φ.leafSize) ∧
    ((∀ n : Nat, HasB2FormulaSizeLe (modFn n 2) n) ∧
      (∀ (n : Nat) (φ : B2Form n), φ.eval = modFn n 3 → n * Nat.log2 (n / 2) ≤ 12 * φ.leafSize) ∧
      ∀ C : Nat, ∃ N : Nat, ∀ n ≥ N,
        HasB2FormulaSizeLe (modFn n 2) n ∧ ∀ φ : B2Form n, φ.eval = modFn n 3 → C * n < φ.leafSize)

/-- Complete verified instance of `Sergeev12FormulaPackage`, assembling all constructive upper bounds,
exact encoders, printed-errata refutations, and FMP82 contrast theorems. -/
theorem sergeev12_formula_complexity_atlas : Sergeev12FormulaPackage where
  encoders_and_roots := sergeev12_encoder_and_root_certs
  errata_witnesses := by
    refine ⟨⟨fnOfList false [true, false, false, false, true], mdfa_omitted_overline_refutation.1⟩,
      ⟨eq2_printed_alpha_pow_refutation.1.2.2.1, eq2_printed_alpha_pow_refutation.2.2.2.1⟩,
      ⟨fnOfList false [false, true, true, false, false, true, true, false, false], sfa7_spurious_overline_refutation.1⟩⟩
  sym_b2_upper := sergeev12_sym_b2_upper
  sym_b0_upper := sergeev12_sym_b0_upper
  maj_b2_upper := sergeev12_maj_b2_upper
  mult_b2_upper := sergeev12_mult_b2_upper
  maj_b0_sfa5_upper := sergeev12_maj_b0_sfa5_upper
  maj_b0_sfa7_upper := sergeev12_maj_b0_sfa7_upper
  mult_b0_upper := sergeev12_mult_b0_upper
  maj_two_sided := sergeev12_vs_fmp82_majority_bounds.2.2.1
  circuit_vs_formula := sergeev12_circuit_vs_formula_maj_sandwich
  sym_dichotomy := fun σ => fmp82_symmetric_dichotomy σ
  exact_small_sizes := ⟨maj3_exact_b2_formula_size, parity4_exact_b2_formula_size⟩
  parity_separations := ⟨fmp82_parity_vs_maj_b2_separation, fmp82_parity_vs_mod3_b2_separation⟩

end PNP.Sergeev12FormulaComplexityAtlas
