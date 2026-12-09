/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BDS22RelativeRankBarrierCore
import PNP.LSTSharpnessAndWitnessTheorem
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# BDS '22 Golden-Ratio Lower Bounds, `LST` Sharpness Contrast, and Four-Barrier Atlas

This atlas module unifies the constant-depth algebraic circuit lower bounds and the relative-rank
proof barrier of C. S. Bhargav, Sagnik Dutta, and Nitin Saxena (*Improved Lower Bound, and Proof
Barrier, for Constant Depth Algebraic Circuits*, *MFCS 2022*, LIPIcs Vol. 241, Art. 18,
`https://doi.org/10.4230/LIPIcs.MFCS.2022.18`) with the `LST '21` `IMM` lower bounds and sharpness
frontiers, the repaired literature errata `[BDS22-E1..E7]`, and the repository's complexity barriers:

1. **Fibonacci / Golden-Ratio Exponent & Errata Witnesses (`Section 1`):**
   - `G(Δ) = F(Δ) - 1` with `F(0) = 1, F(1) = 2`, the strict improvements `G(Δ) < 2^Δ - 1` and
     `G(2Δ) < 2^(2Δ) - 1`, the bracket `φ^n ≤ F(n) ≤ 2 φ^n`, the repaired Diophantine inequality
     `(3)`, the fractional-cost decay of `Claim 19`, and kernel-checked witnesses for
     `[BDS22-E1]`, `[BDS22-E3]`, and `[BDS22-E5]`.
2. **All-Field Lower Bounds (`Section 2`):**
   - The relative-rank ceiling `Lemma 7`, the greedy `IMM` projection `Lemma 5`, the set-multilinear
     lower bound `Theorem 2` (exponent `G(Δ)`), and the unrestricted constant-depth lower bound
     `Theorem 1` (exponent `G(2Δ)`), each over every field.
3. **Relative-Rank Barrier (`Section 3`):**
   - Rank maximality `(P1)`, the size upper bounds `Lemma 11` and `Claim 15` (`P_Δ`, and `Q_Δ`
     guarded by `Δ ≥ 2` per `[BDS22-E4]`), the multi-size achievability `Theorem 3`, and the
     impossibility barrier `Corollary 4`.
4. **`LST` Sharpness Contrast (`Section 4`):**
   - `LST`'s `IMM` lower bound with degree exponent `4^Δ - 1` against the BDS '22 exponent
     `G(2Δ)` (`bds22_degree_threshold_le_lst`), the balanced-word collapse, and the
     `Δ = Ω(log log d)` escalation limit.
5. **Barrier Integration (`Sections 5–6`):**
   - Anchors to Aaronson–Wigderson algebrization (`AlgebrizationBarrier`), Razborov–Rudich natural
     proofs (`NaturalProofsBarrier`), and Pich–Krajíček `V⁰` / `VTC⁰` / `VNC¹` bounded-arithmetic
     unprovability (`PichVTC0AndVNC1Unprovability`), with the `Peano` consistency typeclass
     hypothesis of `PNP.GrandBarrierSynthesis` isolated strictly inside `section PeanoCapstone`.
-/

set_option autoImplicit false

namespace PNP.BDS22GoldenRatioLSTAndBarrierAtlas

open scoped BigOperators
open PNP.IteratedMatrixMultCore
open PNP.LSTSetMultilinearImbalancedCore
open PNP.LSTConstantDepthConversionCore
open PNP.LSTSharpnessAndWitnessTheorem
open PNP.BDS22FibonacciDiophantineCore
open PNP.BDS22DirichletFractionalCostCore
open PNP.BDS22RankMaxFormulaCore
open PNP.BDS22RelativeRankBarrierCore

/-! ## Section 1: Fibonacci Exponent `G(Δ) = F(Δ) - 1`, Golden-Ratio Bracket, & Errata Witnesses -/

/-- **BDS '22 Fibonacci / Golden-Ratio Exponent Atlas
(`bds22_fibonacci_golden_ratio_and_errata_atlas`):**
Packages the arithmetic backbone of the improved exponent:
1. `bdsFib n = Nat.fib (n + 2)`, the recurrence `G(i + 2) = G(i + 1) + G(i) + 1`, the strict
   improvements `G(Δ) < 2^Δ - 1` (`Δ ≥ 3`) and `G(2Δ) < 2^(2Δ) - 1` (`Δ ≥ 2`), and the golden-ratio
   bracket `φ^n ≤ F(n) ≤ 2 φ^n` (`φ^2 = φ + 1`, `3/2 < φ < 2`);
2. the repaired Diophantine inequality `(3)` (`[BDS22-E2, E3]`, with `λ ≥ 3` per `[BDS22-E1]`);
3. the fractional-cost decay `fc(δ) ≤ 1 / R^(G(δ + 1) - 1)` (`Claim 19`, `[BDS22-E5]`);
4. kernel-checked witnesses for `[BDS22-E1]` (the `λ = 2` counterexample), `[BDS22-E3]` (a strictly
   negative signed sum), and `[BDS22-E5]` (an exact rational denominator). -/
theorem bds22_fibonacci_golden_ratio_and_errata_atlas :
    ((∀ n : Nat, bdsFib n = Nat.fib (n + 2)) ∧
      (∀ i : Nat, bdsG (i + 2) = bdsG (i + 1) + bdsG i + 1) ∧
      (∀ Δ : Nat, 3 ≤ Δ → bdsG Δ < 2 ^ Δ - 1) ∧
      (∀ {Δ : Nat}, 2 ≤ Δ → bdsG (2 * Δ) < 2 ^ (2 * Δ) - 1) ∧
      (∀ n : Nat, goldenRatio ^ n ≤ (bdsFib n : ℝ) ∧ (bdsFib n : ℝ) ≤ 2 * goldenRatio ^ n) ∧
      goldenRatio ^ 2 = goldenRatio + 1 ∧ (3 / 2 : ℝ) < goldenRatio ∧ goldenRatio < 2) ∧
    (∀ {Δ lam δ a : Nat}, 2 ≤ Δ → 3 ≤ lam → 2 ≤ δ → δ ≤ Δ → 8 * a < lam ^ bdsG (δ - 1) →
      (a : ℚ) / (8 * (lam : ℚ) ^ (bdsG δ - 1)) ≤
        min ((((a * bdsP Δ lam) % bdsQ Δ lam : Nat) : ℚ) / (bdsQ Δ lam : ℚ))
          (1 - (((a * bdsP Δ lam) % bdsQ Δ lam : Nat) : ℚ) / (bdsQ Δ lam : ℚ))) ∧
    (∀ {R : ℚ}, 2 ≤ R → ∀ (α : ℚ) (δ : Nat), bdsFc R α δ ≤ 1 / R ^ (bdsG (δ + 1) - 1)) ∧
    ((bdsCAbs 6 2 0 = 932 ∧ 932 < 2 ^ (bdsG 5 - bdsG 1) / 2) ∧
      (∑ m ∈ Finset.range 3, bdsC 4 3 m * (([0, 1, 0][m]?.getD 0 : Nat) : ℤ) = -9) ∧
      bdsFc 3 (1 / 2) 1 = 0) :=
  ⟨⟨bdsFib_eq_natFib, bdsG_add_two, bdsG_lt_two_pow_sub_one, fun hΔ => bdsG_two_mul_lt hΔ,
      bdsFib_golden_bracket, goldenRatio_sq, goldenRatio_bounds.1, goldenRatio_bounds.2⟩,
    fun hΔ hlam hδ hδΔ ha => bds22_ineq3_mod_dist_ge hΔ hlam hδ hδΔ ha,
    fun hR α δ => bds22_claim19_fc_decay hR α δ,
    ⟨bds22_erratum_e1_lambda2_counterexample, bds22_erratum_e3_neg_sum_witness,
      bds22_erratum_e5_rational_fc_zero⟩⟩

/-! ## Section 2: All-Field Lower Bounds — `Lemma 7`, `Lemma 5`, `Theorem 2`, & `Theorem 1` -/

/-- **BDS '22 All-Field Golden-Ratio Lower-Bound Atlas
(`bds22_all_field_golden_ratio_lower_bound_atlas`):**
Packages over every `[Field F]`:
1. **`Lemma 7`:** every wire of product depth `≤ δ` on at least `λ^{G(δ)} / 8` blocks of a
   `{(q - p) * mult, -q * mult}`-valued word has relative rank `≤ size^δ * 2^{-kλ/128}`;
2. **`Lemma 5`:** the greedy projection of `IMM` onto the unbiased `{wpos, -k}` word is
   set-multilinear with relative rank `≥ 2^{-2k}`;
3. **`Theorem 2`:** set-multilinear product-depth-`Δ` circuits for the projected `IMM` have size
   `2^{Ω(kλ)/Δ}` under `λ^{G(Δ)} ≤ 8d` (`G(Δ) = F(Δ) - 1 < 2^Δ - 1`, `[BDS22-E6]` window for `k`);
4. **`Theorem 1`:** unrestricted product-depth-`Δ` circuits for `immPoly F n d` obey the same bound
   at depth `2Δ` (`G(2Δ) = F(2Δ) - 1 < 2^(2Δ) - 1`) whenever `d!`-type scalars are invertible. -/
theorem bds22_all_field_golden_ratio_lower_bound_atlas :
    (∀ (F : Type) [Field F] {d Δ lam mult : Nat}, 2 ≤ Δ → 3 ≤ lam → 1 ≤ mult →
      ∀ {w : WordSig d},
        (∀ idx : Fin d,
          w idx = (((bdsQ Δ lam - bdsP Δ lam) * mult : Nat) : ℤ) ∨
          w idx = -(((bdsQ Δ lam * mult : Nat) : ℤ))) →
        ∀ (C : SetMultilinAlgCircuit F w), C.WellFormed →
        ∀ δ : Nat, 1 ≤ δ → δ ≤ Δ → ∀ i, i < C.gates.length →
          C.wireProdDepth i ≤ δ → lam ^ bdsG δ ≤ 8 * (C.wireSet i).card →
          evalImbalancedRelRank F w (C.wireSet i) (C.evalWire i) ≤
            (C.size : ℚ) ^ δ * (1 / 2 : ℚ) ^ ((bdsQ Δ lam * mult * lam) / 128)) ∧
    (∀ (F : Type) [Field F] {wpos k d : Nat}, 1 ≤ wpos → wpos ≤ k →
      IsSetMultilinearOn (greedyTwoWeightWord wpos k d) Finset.univ (greedyImmWordPoly F wpos k d) ∧
        (1 / 2 : ℚ) ^ (2 * k) ≤
          evalImbalancedRelRank F (greedyTwoWeightWord wpos k d) Finset.univ
            (greedyImmWordPoly F wpos k d)) ∧
    (∀ (F : Type) [Field F] {Δ lam d n : Nat}, 2 ≤ Δ → 3 ≤ lam → 1 ≤ d →
      lam ^ bdsG Δ ≤ 8 * d → 8 * bdsQ Δ lam ≤ Nat.log 2 n →
      let q := bdsQ Δ lam; let p := bdsP Δ lam
      let mult := Nat.log 2 n / (4 * q); let k := q * mult; let wpos := (q - p) * mult
      Nat.log 2 n / 4 ≤ 2 * k ∧ 2 * k ≤ Nat.log 2 n / 2 ∧ 4 ^ (2 * k) ≤ n ∧
        bdsG Δ < 2 ^ Δ - 1 ∧
        ∀ (C : SetMultilinAlgCircuit F (greedyTwoWeightWord wpos k d)),
          C.WellFormed → C.prodDepth ≤ Δ → C.wireSet C.out = Finset.univ →
          ∀ {c : F}, c ≠ 0 → C.eval = c • greedyImmWordPoly F wpos k d →
          2 ^ ((k * lam) / 128) ≤ C.size ^ Δ * 2 ^ (2 * k) ∧
            (512 ≤ lam → 2 ^ ((k * lam) / 256) ≤ C.size ^ Δ)) ∧
    (∀ (F : Type) [Field F] {Δ lam d n : Nat} [NeZero n], HasInvertibleUpTo F d → 1 ≤ Δ →
      3 ≤ lam → 1 ≤ d → lam ^ bdsG (2 * Δ) ≤ 8 * d → 8 * bdsQ (2 * Δ) lam ≤ Nat.log 2 n →
      let q := bdsQ (2 * Δ) lam
      let mult := Nat.log 2 n / (4 * q); let k := q * mult
      4 ^ (2 * k) ≤ n ∧ bdsG (2 * Δ) < 2 ^ (2 * Δ) - 1 ∧
        ∀ (C : ConstDepthAlgCircuit F (d * (n * n))),
          C.WellFormed → C.prodDepth ≤ Δ → C.eval = immPoly F n d →
          2 ^ ((k * lam) / 128) ≤ (lstConvOverhead d * C.wireSize) ^ (2 * Δ) * 2 ^ (2 * k) ∧
            (512 ≤ lam → lstConvOverhead d ^ (2 * Δ) ≤ 2 ^ ((k * lam) / 512) →
              2 ^ ((k * lam) / 512) ≤ C.wireSize ^ (2 * Δ))) :=
  ⟨fun F _ _ _ _ _ hΔ hlam hmult _ hw C hWF δ hδ1 hδΔ i hi hpd hlarge =>
      bds22_lemma7_relRank_ub F hΔ hlam hmult hw C hWF δ hδ1 hδΔ i hi hpd hlarge,
    fun F _ _ _ _ hwpos hwk => bds22_lemma5_greedy_imm_proj F hwpos hwk,
    fun F _ _ _ _ _ hΔ hlam hd hdl hn => bds22_theorem2_setMultilin_lb F hΔ hlam hd hdl hn,
    fun F _ _ _ _ _ _ hinv hΔ hlam hd hdl hn =>
      bds22_theorem1_general_circuit_lb F hinv hΔ hlam hd hdl hn⟩

/-! ## Section 3: Relative-Rank Barrier — `(P1)`, `Lemma 11`, `Claim 15`, `Theorem 3`, `Corollary 4` -/

/-- **BDS '22 Relative-Rank Barrier Atlas (`bds22_relative_rank_barrier_atlas`):**
Packages over every `[Field F]`:
1. **`(P1)`:** `rankMaxWordPoly` attains the maximum relative rank `2^{-|w_S|}`;
2. **`Lemma 11`:** two-weight `{wpos, -k}` words have depth-`Δ` set-multilinear circuits of size
   `≤ max 1 |S|^Δ * 2^{12kΔR}` attaining relative rank `2^{-|w_S|}`;
3. **`Claim 15`:** `γ`-weight words reach sizes `P_Δ` (`Δ ≥ 1`) and `Q_Δ` (`Δ ≥ 2`, `[BDS22-E4]`);
4. **`Theorem 3`:** every size profile `s` (`1 ≤ s i ≤ k`, at most `γ` distinct sizes) has a greedy
   balanced signing and every admissible base-4 rounding (`d ≤ ⌊log_2 n⌋ / 4`, `[BDS22-E7]`)
   attaining relative rank `≥ 2^{-(k + 3d)}` at sizes `P_Δ` and `Q_Δ`;
5. **`Corollary 4`:** any universal depth-`Δ` relative-rank ceiling `size^Δ * 2^{-M}` over such
   rounded words is capped by `2^M ≤ P_Δ^Δ * 2^{k + 3d}` and `2^M ≤ Q_Δ^Δ * 2^{k + 3d}`. -/
theorem bds22_relative_rank_barrier_atlas :
    (∀ (F : Type) [Field F] {d : Nat} {w : WordSig d}, IsNonzeroWord w →
      ∀ (S : Finset (Fin d)) (vp : WordPairing w S) (τ : WordBit w → Bool),
        (imbalPDMatrix w S (rankMaxWordPoly F w S vp τ)).rank =
          2 ^ (2 * min (posWeight w S) (negWeight w S)) ∧
        evalImbalancedRelRank F w S (rankMaxWordPoly F w S vp τ) =
          (1 / 2 : ℚ) ^ (signedWeight w S).natAbs) ∧
    (∀ (F : Type) [Field F] {d wpos k Δ R : Nat}, 2 ≤ Δ → 3 ≤ R → ∀ {w : WordSig d},
      (∀ i : Fin d, w i = (wpos : ℤ) ∨ w i = -((k : ℤ))) → 1 ≤ wpos → 1 ≤ k → wpos ≤ k →
      (max 1 d : ℚ) ≤ (R : ℚ) ^ bdsG Δ →
      ∀ (S : Finset (Fin d)), (signedWeight w S).natAbs ≤ k →
      ∃ C : SetMultilinAlgCircuit F w,
        C.WellFormed ∧ C.wireSet C.out = S ∧ C.prodDepth ≤ Δ ∧
        C.size ≤ max 1 S.card ^ Δ * 2 ^ (12 * k * Δ * R) ∧
        evalImbalancedRelRank F w S C.eval = (1 / 2 : ℚ) ^ (signedWeight w S).natAbs) ∧
    (∀ (F : Type) [Field F] {d k γ : Nat}, 1 ≤ k → ∀ {w : WordSig d}, IsNonzeroWord w →
      ∀ (S : Finset (Fin d)), (∀ i ∈ S, 1 ≤ (w i).natAbs ∧ (w i).natAbs ≤ k) →
      (S.image w).card ≤ γ → (signedWeight w S).natAbs ≤ k →
      (∀ Δ R : Nat, 1 ≤ Δ → 3 ≤ R → (max 1 d : ℚ) ≤ (R : ℚ) ^ bdsG Δ →
        ∃ C : SetMultilinAlgCircuit F w,
          C.WellFormed ∧ C.wireSet C.out = S ∧ C.prodDepth ≤ Δ ∧
          C.size ≤ max 1 S.card ^ Δ * 2 ^ (62 * k * max 1 γ * Δ * R) ∧
          evalImbalancedRelRank F w S C.eval = (1 / 2 : ℚ) ^ (signedWeight w S).natAbs) ∧
      (∀ Δ Rprev : Nat, 2 ≤ Δ → 3 ≤ Rprev → (max 1 d : ℚ) ≤ (Rprev : ℚ) ^ bdsG (Δ - 1) →
        ∃ C : SetMultilinAlgCircuit F w,
          C.WellFormed ∧ C.wireSet C.out = S ∧ C.prodDepth ≤ Δ ∧
          C.size ≤ max 1 S.card ^ Δ * 2 ^ (12 * k * (Δ - 1) * Rprev + 12 * γ * k + 2) ∧
          evalImbalancedRelRank F w S C.eval = (1 / 2 : ℚ) ^ (signedWeight w S).natAbs)) ∧
    (∀ (F : Type) [Field F] {d k γ : Nat}, 1 ≤ k → ∀ (s : Fin d → Nat),
      (∀ i, 1 ≤ s i ∧ s i ≤ k) → (Finset.univ.image s).card ≤ γ →
      let w0 := greedySignedWord s
      (∀ i : Fin d, (w0 i).natAbs = s i) ∧ (signedWeight w0 Finset.univ).natAbs ≤ k ∧
        (Finset.univ.image w0).card ≤ 2 * γ ∧
        (∀ Δ R : Nat, 1 ≤ Δ → 3 ≤ R → (max 1 d : ℚ) ≤ (R : ℚ) ^ bdsG Δ →
          ∃ C : SetMultilinAlgCircuit F w0,
            C.WellFormed ∧ C.wireSet C.out = Finset.univ ∧ C.prodDepth ≤ Δ ∧
            C.size ≤ max 1 d ^ Δ * 2 ^ (62 * k * max 1 (2 * γ) * Δ * R) ∧
            (1 / 2 : ℚ) ^ k ≤ evalImbalancedRelRank F w0 Finset.univ C.eval) ∧
        (∀ Δ Rprev : Nat, 2 ≤ Δ → 3 ≤ Rprev → (max 1 d : ℚ) ≤ (Rprev : ℚ) ^ bdsG (Δ - 1) →
          ∃ C : SetMultilinAlgCircuit F w0,
            C.WellFormed ∧ C.wireSet C.out = Finset.univ ∧ C.prodDepth ≤ Δ ∧
            C.size ≤ max 1 d ^ Δ * 2 ^ (12 * k * (Δ - 1) * Rprev + 12 * (2 * γ) * k + 2) ∧
            (1 / 2 : ℚ) ^ k ≤ evalImbalancedRelRank F w0 Finset.univ C.eval) ∧
        (∀ (n : Nat) (w : WordSig d), d ≤ Nat.log 2 n / 4 → IsNonzeroWord w →
          (∀ i : Fin d, 0 < w0 i ↔ 0 < w i) →
          (∀ i : Fin d, (w0 i).natAbs ≤ (w i).natAbs ∧ (w i).natAbs ≤ (w0 i).natAbs + 1) →
          (signedWeight w Finset.univ).natAbs ≤ k + d ∧
            (∀ Δ R : Nat, 1 ≤ Δ → 3 ≤ R → (max 1 d : ℚ) ≤ (R : ℚ) ^ bdsG Δ →
              ∃ C : SetMultilinAlgCircuit F w,
                C.WellFormed ∧ C.wireSet C.out = Finset.univ ∧ C.prodDepth ≤ Δ ∧
                C.size ≤ max 1 d ^ Δ * 2 ^ (62 * k * max 1 (2 * γ) * Δ * R) ∧
                (1 / 2 : ℚ) ^ (k + 3 * d) ≤ evalImbalancedRelRank F w Finset.univ C.eval) ∧
            (∀ Δ Rprev : Nat, 2 ≤ Δ → 3 ≤ Rprev → (max 1 d : ℚ) ≤ (Rprev : ℚ) ^ bdsG (Δ - 1) →
              ∃ C : SetMultilinAlgCircuit F w,
                C.WellFormed ∧ C.wireSet C.out = Finset.univ ∧ C.prodDepth ≤ Δ ∧
                C.size ≤ max 1 d ^ Δ * 2 ^ (12 * k * (Δ - 1) * Rprev + 12 * (2 * γ) * k + 2) ∧
                (1 / 2 : ℚ) ^ (k + 3 * d) ≤ evalImbalancedRelRank F w Finset.univ C.eval))) ∧
    (∀ (F : Type) [Field F] {d k γ Δ M : Nat}, 1 ≤ k → ∀ (s : Fin d → Nat),
      (∀ i, 1 ≤ s i ∧ s i ≤ k) → (Finset.univ.image s).card ≤ γ →
      ∀ {n : Nat} {w : WordSig d}, d ≤ Nat.log 2 n / 4 → IsNonzeroWord w →
      (∀ i : Fin d, 0 < greedySignedWord s i ↔ 0 < w i) →
      (∀ i : Fin d, (greedySignedWord s i).natAbs ≤ (w i).natAbs ∧
        (w i).natAbs ≤ (greedySignedWord s i).natAbs + 1) →
      (∀ C : SetMultilinAlgCircuit F w,
        C.WellFormed → C.prodDepth ≤ Δ → C.wireSet C.out = Finset.univ →
        evalImbalancedRelRank F w Finset.univ C.eval ≤ (C.size : ℚ) ^ Δ * (1 / 2 : ℚ) ^ M) →
      (∀ R : Nat, 1 ≤ Δ → 3 ≤ R → (max 1 d : ℚ) ≤ (R : ℚ) ^ bdsG Δ →
        2 ^ M ≤ (max 1 d ^ Δ * 2 ^ (62 * k * max 1 (2 * γ) * Δ * R)) ^ Δ * 2 ^ (k + 3 * d)) ∧
      (∀ Rprev : Nat, 2 ≤ Δ → 3 ≤ Rprev → (max 1 d : ℚ) ≤ (Rprev : ℚ) ^ bdsG (Δ - 1) →
        2 ^ M ≤ (max 1 d ^ Δ * 2 ^ (12 * k * (Δ - 1) * Rprev + 12 * (2 * γ) * k + 2)) ^ Δ *
          2 ^ (k + 3 * d))) :=
  ⟨fun F _ _ _ hw S vp τ => bds22_p1_rankMaxWordPoly F hw S vp τ,
    fun F _ _ _ _ _ _ hΔ hR _ hw hwpos hk hle hdR S hwS =>
      bds22_lemma11_twoWeight F hΔ hR hw hwpos hk hle hdR S hwS,
    fun F _ _ _ _ hk _ hw S hb hγ hwS => bds22_claim15_multiWeight F hk hw S hb hγ hwS,
    fun F _ _ _ _ hk s hs hγ => bds22_theorem3_multiSize_barrier F hk s hs hγ,
    fun F _ _ _ _ _ _ hk s hs hγ _ _ hd hwnz hsign habs hrel =>
      bds22_corollary4_relative_rank_barrier F hk s hs hγ hd hwnz hsign habs hrel⟩

/-! ## Section 4: `LST` Sharpness Contrast — `4^Δ - 1` vs. `G(2Δ) = F(2Δ) - 1` -/

/-- **BDS '22 Degree Threshold Is Implied by `LST`'s (`bds22_degree_threshold_le_lst`):**
For every `Λ ≥ 1` and `Δ ≥ 2`, `Λ ^ G(2Δ) ≤ Λ * lstBeta Λ (2Δ)`. Hence whenever the `LST` degree
hypothesis `Λ * lstBeta Λ (2Δ) ≤ d` (degree exponent `2^(2Δ) - 1 = 4^Δ - 1` in `Λ`) holds, the
BDS '22 hypothesis `λ ^ G(2Δ) ≤ 8 * d` of `bds22_theorem1_general_circuit_lb` holds at `λ = Λ`. -/
theorem bds22_degree_threshold_le_lst {Λ Δ : Nat} (hΛ : 1 ≤ Λ) (hΔ : 2 ≤ Δ) :
    Λ ^ bdsG (2 * Δ) ≤ Λ * lstBeta Λ (2 * Δ) := by
  have hG : bdsG (2 * Δ) < 2 ^ (2 * Δ) - 1 := bdsG_two_mul_lt hΔ
  have hpow : 2 ^ (2 * Δ) = 2 * 2 ^ (2 * Δ - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hpos : 1 ≤ 2 ^ (2 * Δ - 1) := Nat.one_le_two_pow
  have hexp : bdsG (2 * Δ) ≤ 1 + 2 * (2 ^ (2 * Δ - 1) - 1) := by omega
  rw [lstBeta_closed_form Λ (2 * Δ) (by omega)]
  calc Λ ^ bdsG (2 * Δ) ≤ Λ ^ (1 + 2 * (2 ^ (2 * Δ - 1) - 1)) := Nat.pow_le_pow_right hΛ hexp
    _ = Λ * (Λ ^ 2) ^ (2 ^ (2 * Δ - 1) - 1) := by rw [pow_add, pow_one, pow_mul]
    _ ≤ Λ * (8 * Λ ^ 2) ^ (2 ^ (2 * Δ - 1) - 1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (by norm_num)) _)

/-- **Kernel-Checked Exponent Witnesses (`bds22_witness_golden_vs_lst_exponents`):**
At general-circuit product depths `Δ = 1, 2, 3, 4`, the BDS '22 exponents
`G(2Δ) = 2, 7, 20, 54` lie strictly below the `LST` exponents `4^Δ - 1 = 3, 15, 63, 255`. -/
theorem bds22_witness_golden_vs_lst_exponents :
    (bdsG 2 = 2 ∧ 2 < 4 ^ 1 - 1) ∧ (bdsG 4 = 7 ∧ 7 < 4 ^ 2 - 1) ∧
      (bdsG 6 = 20 ∧ 20 < 4 ^ 3 - 1) ∧ (bdsG 8 = 54 ∧ 54 < 4 ^ 4 - 1) := by
  decide

/-- **BDS '22 vs. `LST '21` Sharpness Atlas (`bds22_vs_lst_golden_ratio_sharpness_atlas`):**
Contrasts:
1. `LST`'s unrestricted constant-depth `IMM` lower bound under `Λ * lstBeta Λ (2Δ) ≤ d`
   (`lst_constant_depth_imm_superpoly_lb`) and its separation from every fixed polynomial
   (`lst_constant_depth_imm_beats_any_poly`);
2. the weaker BDS '22 degree hypothesis `λ ^ G(2Δ) ≤ 8 * d` (`bds22_degree_threshold_le_lst`) with
   kernel-checked exponent witnesses (`bds22_witness_golden_vs_lst_exponents`);
3. the balanced `1:1` word collapse to depth `2` (`sharpness_balanced_word_collapse`), showing that
   imbalance is essential to both relative-rank arguments;
4. the `Δ = Ω(log log d)` escalation limit and the explicit `O(log d)`-depth polynomial-size
   `immPoly` circuit (`sharpness_depth_loglog_escalation_limit`, `witness_loglog_depth_threshold`). -/
theorem bds22_vs_lst_golden_ratio_sharpness_atlas :
    (∀ (F : Type) [Field F] {r d Δ Λ : Nat}, HasInvertibleUpTo F d → 2 ≤ r → 1 ≤ d → 1 ≤ Δ →
      4 ≤ Λ → 4 * Λ * lstBeta Λ (2 * Δ) ≤ Nat.fib r → Λ * lstBeta Λ (2 * Δ) ≤ d →
      ∀ (C : ConstDepthAlgCircuit F (d * (4 ^ Nat.fib (r + 2) * 4 ^ Nat.fib (r + 2)))),
        C.WellFormed → C.prodDepth ≤ Δ → C.eval = immPoly F (4 ^ Nat.fib (r + 2)) d →
        2 ^ (Nat.fib r * (Λ - 3)) ≤ lstConvOverhead d * C.wireSize ∧
          (lstConvOverhead d ≤ 2 ^ Nat.fib r →
            2 ^ (Nat.fib r * (Λ - 4)) ≤ C.wireSize ∧
            (4 ^ Nat.fib (r + 2)) ^ (Λ - 4) ≤ C.wireSize ^ 6)) ∧
    (∀ Δ c k : Nat, 1 ≤ Δ →
      ∃ r d : Nat, 2 ≤ r ∧ 1 ≤ d ∧
        let n := 4 ^ Nat.fib (r + 2)
        let N := d * (n * n)
        ∀ C : ConstDepthAlgCircuit ℚ N,
          C.WellFormed → C.prodDepth ≤ Δ → C.eval = immPoly ℚ n d →
          c * (N + 2) ^ k < C.wireSize) ∧
    ((∀ {Λ Δ : Nat}, 1 ≤ Λ → 2 ≤ Δ → Λ ^ bdsG (2 * Δ) ≤ Λ * lstBeta Λ (2 * Δ)) ∧
      (∀ {Λ Δ d : Nat}, 1 ≤ Λ → 2 ≤ Δ → Λ * lstBeta Λ (2 * Δ) ≤ d → Λ ^ bdsG (2 * Δ) ≤ 8 * d) ∧
      ((bdsG 2 = 2 ∧ 2 < 4 ^ 1 - 1) ∧ (bdsG 4 = 7 ∧ 7 < 4 ^ 2 - 1) ∧
        (bdsG 6 = 20 ∧ 20 < 4 ^ 3 - 1) ∧ (bdsG 8 = 54 ∧ 54 < 4 ^ 4 - 1))) ∧
    (∀ (F : Type) [Field F] {K m : Nat}, 1 ≤ K →
      (∀ k : Fin m, signedWeight (balWord K m) ({balEven k, balOdd k} : Finset _) = 0) ∧
      evalImbalancedRelRank F (balWord K m) Finset.univ (balDiagPoly F K m) = 1 ∧
      (∃ C : SetMultilinAlgCircuit F (balWord K m),
        C.WellFormed ∧ C.prodDepth ≤ 2 ∧ C.wireSet C.out = Finset.univ ∧
        C.eval = balDiagPoly F K m ∧ C.size ≤ m * (3 * 4 ^ K + 1) + 2)) ∧
    ((∀ {d Δ Λ : Nat}, 1 ≤ d → 1 ≤ Δ → 2 ≤ Λ → Nat.log 2 d + 2 ≤ 2 ^ (2 * Δ - 1) →
        d < Λ * lstBeta Λ (2 * Δ)) ∧
      (∀ (R : Type) [CommRing R] {n d : Nat} [NeZero n], 1 ≤ d →
        ∃ C : ConstDepthAlgCircuit R (d * (n * n)),
          C.WellFormed ∧ C.prodDepth ≤ Nat.log 2 d + 1 ∧ C.eval = immPoly R n d ∧
          C.wireSize ≤ 8 * d * (n ^ 3 + n ^ 2) + 1) ∧
      (2 * lstBeta 2 2 ≤ 100 ∧ 100 < 2 * lstBeta 2 4)) :=
  ⟨fun F _ _ _ _ _ hinv hr hd hΔ hΛ hK hdge C hWF hpd hev =>
      lst_constant_depth_imm_superpoly_lb hinv hr hd hΔ hΛ hK hdge C hWF hpd hev,
    lst_constant_depth_imm_beats_any_poly,
    ⟨fun hΛ hΔ => bds22_degree_threshold_le_lst hΛ hΔ,
      fun hΛ hΔ hd => (bds22_degree_threshold_le_lst hΛ hΔ).trans
        (hd.trans (Nat.le_mul_of_pos_left _ (by norm_num))),
      bds22_witness_golden_vs_lst_exponents⟩,
    fun F _ _ _ hK => sharpness_balanced_word_collapse F hK,
    ⟨sharpness_depth_loglog_escalation_limit.1, sharpness_depth_loglog_escalation_limit.2,
      witness_loglog_depth_threshold⟩⟩

/-! ## Section 5: Algebrization, Natural Proofs, and Bounded-Arithmetic Barrier Anchors -/

/-- **Classical & Bounded-Arithmetic Barrier Anchors
(`bds22_classical_and_bounded_arithmetic_barrier_anchors`):**
Links the BDS '22 algebraic lower bounds and relative-rank barrier to the repository's
unconditional and PRF-conditional barriers (with zero arithmetic consistency assumption):
1. Aaronson–Wigderson bidirectional algebrization barrier
   (`algebrization_prevents_p_eq_np_and_p_neq_np`),
2. Razborov–Rudich natural proofs barrier (`razborov_rudich_natural_proofs_barrier`),
3. Unconditional `V⁰ ⊊ VTC⁰ ⊆ VNC¹ ⊆ V¹` witnessing contrast
   (`v0_vtc0_vnc1_unconditional_witnessing_contrast`). -/
theorem bds22_classical_and_bounded_arithmetic_barrier_anchors :
    (((∀ L : List Bool → Bool,
          PNP.OracleComplexityClasses.InNPA
            (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L →
          PNP.OracleComplexityClasses.InPA
            (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L) ∧
        PNP.OracleComplexityClasses.InPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.SelfReduciblePSPACE.bstarQBF)
          (PNP.SelfReduciblePSPACE.qbfOracleSatBool PNP.SelfReduciblePSPACE.bstarQBF)) ∧
      ((PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
            (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
          ¬ PNP.OracleComplexityClasses.InPA
            (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
            (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle)) ∧
        (PNP.OracleComplexityClasses.InNPA
            (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
            (PNP.CircuitClosureOracle.satBool
              (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)) ∧
          ¬ PNP.OracleComplexityClasses.InPA PNP.AlgebrizationBarrier.sepOracle
            (PNP.CircuitClosureOracle.satBool
              (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle))))) ∧
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    ((∀ L Γ Δ,
        Nonempty (PNP.SecondOrderBoundedArith.V0CalcProof L Γ Δ) →
        Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof L Γ Δ)) ∧
      (∀ L Γ Δ,
        Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof L Γ Δ) →
        Nonempty (PNP.SecondOrderBoundedArith.VNC1Proof L Γ Δ)) ∧
      (∀ L Γ Δ,
        Nonempty (PNP.SecondOrderBoundedArith.VNC1Proof L Γ Δ) →
        Nonempty (PNP.SecondOrderBoundedArith.V1Proof L Γ Δ)) ∧
      IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm])) :=
  ⟨⟨PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np.1,
    PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np.2.1⟩,
   PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   ⟨PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.1,
    PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.1,
    PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.1,
    PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.2.2⟩⟩

/-! ## Section 6: Four-Barrier & BDS '22 Golden-Ratio Grand Capstone -/

section PeanoCapstone

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-- **Grand Four-Barrier & BDS '22 Golden-Ratio Capstone
(`bds22_grand_barrier_and_golden_ratio_capstone`):**
Unites the unrestricted constant-depth `IMM` lower bound `Theorem 1` (exponent
`G(2Δ) = F(2Δ) - 1`), the relative-rank impossibility barrier `Corollary 4`, the degree-threshold
comparison with `LST` (`bds22_degree_threshold_le_lst`), and the four-barrier synthesis of
`PNP.GrandBarrierSynthesis` (whose `Peano` consistency typeclass hypothesis is isolated strictly
to this section). -/
theorem bds22_grand_barrier_and_golden_ratio_capstone [Entailment.Consistent Peano] :
    (∀ (F : Type) [Field F] {Δ lam d n : Nat} [NeZero n], HasInvertibleUpTo F d → 1 ≤ Δ →
      3 ≤ lam → 1 ≤ d → lam ^ bdsG (2 * Δ) ≤ 8 * d → 8 * bdsQ (2 * Δ) lam ≤ Nat.log 2 n →
      let q := bdsQ (2 * Δ) lam
      let mult := Nat.log 2 n / (4 * q); let k := q * mult
      4 ^ (2 * k) ≤ n ∧ bdsG (2 * Δ) < 2 ^ (2 * Δ) - 1 ∧
        ∀ (C : ConstDepthAlgCircuit F (d * (n * n))),
          C.WellFormed → C.prodDepth ≤ Δ → C.eval = immPoly F n d →
          2 ^ ((k * lam) / 128) ≤ (lstConvOverhead d * C.wireSize) ^ (2 * Δ) * 2 ^ (2 * k) ∧
            (512 ≤ lam → lstConvOverhead d ^ (2 * Δ) ≤ 2 ^ ((k * lam) / 512) →
              2 ^ ((k * lam) / 512) ≤ C.wireSize ^ (2 * Δ))) ∧
    (∀ (F : Type) [Field F] {d k γ Δ M : Nat}, 1 ≤ k → ∀ (s : Fin d → Nat),
      (∀ i, 1 ≤ s i ∧ s i ≤ k) → (Finset.univ.image s).card ≤ γ →
      ∀ {n : Nat} {w : WordSig d}, d ≤ Nat.log 2 n / 4 → IsNonzeroWord w →
      (∀ i : Fin d, 0 < greedySignedWord s i ↔ 0 < w i) →
      (∀ i : Fin d, (greedySignedWord s i).natAbs ≤ (w i).natAbs ∧
        (w i).natAbs ≤ (greedySignedWord s i).natAbs + 1) →
      (∀ C : SetMultilinAlgCircuit F w,
        C.WellFormed → C.prodDepth ≤ Δ → C.wireSet C.out = Finset.univ →
        evalImbalancedRelRank F w Finset.univ C.eval ≤ (C.size : ℚ) ^ Δ * (1 / 2 : ℚ) ^ M) →
      (∀ R : Nat, 1 ≤ Δ → 3 ≤ R → (max 1 d : ℚ) ≤ (R : ℚ) ^ bdsG Δ →
        2 ^ M ≤ (max 1 d ^ Δ * 2 ^ (62 * k * max 1 (2 * γ) * Δ * R)) ^ Δ * 2 ^ (k + 3 * d)) ∧
      (∀ Rprev : Nat, 2 ≤ Δ → 3 ≤ Rprev → (max 1 d : ℚ) ≤ (Rprev : ℚ) ^ bdsG (Δ - 1) →
        2 ^ M ≤ (max 1 d ^ Δ * 2 ^ (12 * k * (Δ - 1) * Rprev + 12 * (2 * γ) * k + 2)) ^ Δ *
          2 ^ (k + 3 * d))) ∧
    (∀ {Λ Δ : Nat}, 1 ≤ Λ → 2 ≤ Δ → Λ ^ bdsG (2 * Δ) ≤ Λ * lstBeta Λ (2 * Δ)) ∧
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    (∀ q : PNP.GrandBarrierSynthesis.Word,
      PNP.OracleCounterexample.counterexampleOracle q = PNP.CircuitClosureOracle.bstar q) ∧
    (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar) ∧
    (∀ {B S D_bound T_fast : Nat → Nat},
      PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False) := by
  have hgb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨bds22_all_field_golden_ratio_lower_bound_atlas.2.2.2,
    bds22_relative_rank_barrier_atlas.2.2.2.2,
    fun hΛ hΔ => bds22_degree_threshold_le_lst hΛ hΔ,
    hgb.2.1.1,
    hgb.1.1.2.2.2.2.2.1,
    hgb.1.1.2.2.2.2.2.2,
    hgb.2.2.2.1⟩

end PeanoCapstone

end PNP.BDS22GoldenRatioLSTAndBarrierAtlas
