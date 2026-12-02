/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ForrelationQuantumQueryCore
import PNP.RazTalAC0FourierTailCore
import PNP.RazTalOracleSeparationTheorem
import PNP.AC0ParityLowerBound
import PNP.AlgebrizationBarrier
import PNP.GrandBarrierSynthesis

/-!
# Grand Atlas: Oracle Separation of `BQP` and `PH` (`PNP.OracleSeparationBQPPHAtlas`)

This atlas synthesizes the complete unconditional four-module formalization of the Raz–Tal
(*STOC 2019* / *J. ACM* 2022) oracle separation `∃ A, BQP^A ⊄ PH^A` and connects it to the
repository's classical `AC⁰` parity lower bound, physical two-tape oracle complexity classes,
three-barriers synthesis, and constructive circuit-lower-bound core:

1. **Pillar 1 (`quantum_forrelation_pillar`, from `PNP.ForrelationQuantumQueryCore`):**
   Exact 2-query and 1-query quantum Forrelation circuits (`quantum_forrelation_amplitude_eq`,
   `forrelation1QueryAcceptProb_eq`, `forrelation1QueryAlg_acceptProb`), parallel binomial
   amplification (`amplifiedForrelationAlg_acceptProb`, `chebyshev_amplification`), and the
   discrete stopped-walk Raz–Tal distribution `forrPMF n` achieving `𝔼_{forrPMF}[Φ] ≥ ε(n)/4`
   and 1-query quantum distinguishing advantage `≥ ε(n)/8` (`quantum_forrelation_separation`).
2. **Pillar 2 (`ac0_fourier_tail_pillar`, from `PNP.RazTalAC0FourierTailCore`):**
   Exact Boolean Fourier inversion and Parseval's identity, the Raz–Tal random-restriction shift
   identity (`multilinearExt_shift_eq_expect_restrict`), exact decision-tree level-`k` `L₁`
   bounds (`decisionTree_fourierL1Level_le`), multi-round Håstad switching via
   `PRSTExpanderSwitchingLemmaCore` (`ac0_multi_round_switching`), unconditional `AC⁰` `L_{1, 2}`
   bounds (`ac0_fourier_l1_level2_bound`), Raz–Tal `AC⁰` pseudorandomness
   (`raztal_ac0_fooling_forrelation`), and concrete Forrelation promise counterexamples
   (`exists_forrelation_promise_counterexample`).
3. **Pillar 3 (`raz_tal_separation_pillar`, from `PNP.RazTalOracleSeparationTheorem`):**
   Relativized `PH^A` over physical `OracleTapeMachine.evalCode` with live embeddings of
   `PNP.OracleComplexityClasses.InPA` and `InNPA`, charged query-length locality, Furst–Saxe–Sipser
   compilation `PH^A → AC⁰` (`ph_oracle_machine_to_ac0`), and the unconditional oracle separation
   `∃ A L, InBQPA A L ∧ ¬ InPHA A L ∧ ¬ InPA A L ∧ ¬ InNPA A L` witnessed by `(razTalOracle, razTalLang)`.
4. **Pillar 4 (`oracle_separation_bqp_ph_grand_atlas`):**
   Cross-repository synthesis uniting Pillars 1–3 with `PNP.AC0ParityLowerBound.parity_not_in_AC0`,
   `PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis`, and
   `PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`.

## Scope Notes

- All theorems in this four-module chain are proved unconditionally in standard Lean 4 with only
  `[propext, Classical.choice, Quot.sound]`, zero unproven obligations, and zero custom axioms.
- The `forrPMF n` distribution uses a finite `t = (2^n)^4`-step stopped random walk with
  randomized rounding rather than continuous truncated Gaussians, preserving exact finite-space
  bounds and avoiding continuous measure-theoretic assumptions.
- The `AC⁰` `L_{1, 2}` bound via multi-round Håstad switching has polylogarithmic exponent
  `(log s)^{2d}` (sufficient for the exponential margin `2^{n/2} / poly(n)` needed by
  `BQP^A ⊄ PH^A`); Tal's tight `(log s)^{d - 1}` exponent is not required for the oracle
  separation and is not claimed here.
- Unrelativized `BQP vs PH` and `P vs NP` remain open; this atlas formalizes the relativized
  oracle separation `∃ A, BQP^A ⊄ PH^A` alongside the repository's barrier theorems.

## References

- Ran Raz and Avishay Tal (2022), *Oracle Separation of `BQP` and `PH`*, J. ACM 69(4):1–21
  (`doi:10.1145/3530258`); preliminary version in STOC 2019, pp. 13–23
  (`doi:10.1145/3313276.3316315`).
- Scott Aaronson and Andris Ambainis (2018), *Forrelation: A Problem That Optimally Separates
  Quantum from Classical Computing*, SIAM J. Comput. 47(3):982–1038 (`doi:10.1137/15M1050902`).
- Avishay Tal (2017), *Tight Bounds on the Fourier Spectrum of `AC⁰`*, CCC 2017, 15:1–15:31
  (`doi:10.4230/LIPIcs.CCC.2017.15`).
- Merrick Furst, James B. Saxe, and Michael Sipser (1984), *Parity, Circuits, and the
  Polynomial-Time Hierarchy*, Math. Systems Theory 17(1):13–27
  (`doi:10.1007/BF01744431`).
-/

set_option autoImplicit false

namespace PNP.OracleSeparationBQPPHAtlas

open scoped BigOperators
open PNP.OracleCircuit (Word)
open PNP.OracleComplexityClasses (InPA InNPA)
open PNP.ForrelationQuantumQueryCore
open PNP.RazTalAC0FourierTailCore
open PNP.RazTalOracleSeparationTheorem

/-! ## Pillar 1: Quantum Forrelation & Raz–Tal Stopped-Walk Advantage -/

/-- **Pillar 1 (`quantum_forrelation_pillar`):**
Bundles the exact 2-query and 1-query quantum Forrelation circuits, parallel Chebyshev
amplification, and the finite stopped-walk distribution `forrPMF n` achieving 1-query quantum
distinguishing advantage `≥ ε(n) / 8` for every `n ≥ 2`. -/
theorem quantum_forrelation_pillar :
    (∀ (n : Nat) (f g : BitVecN n → Bool),
      forrelation2QueryState n f g (zeroBitVec n) = forrelation n f g) ∧
    (∀ (n : Nat) (fg : ForrCoord n → Bool),
      forrelation1QueryAcceptProb n fg = (1 + forrelationSlice n fg) / 2) ∧
    (∀ (n : Nat) (A : Word → Bool),
      algAcceptProb (forrelation1QueryAlg n) A =
        (1 + forrelationSlice n (oracleSlice A n)) / 2) ∧
    (∀ {n : Nat}, 2 ≤ n →
      (∀ fg : ForrCoord n → Bool, 0 ≤ forrPMF n fg) ∧
      (∑ fg : ForrCoord n → Bool, forrPMF n fg = 1) ∧
      rtEps n / 4 ≤ ∑ fg : ForrCoord n → Bool, forrPMF n fg * forrelationSlice n fg ∧
      rtEps n / 8 ≤
        (∑ fg : ForrCoord n → Bool, forrPMF n fg * forrelation1QueryAcceptProb n fg) -
          uniformExpect (forrelation1QueryAcceptProb n)) :=
  ⟨quantum_forrelation_amplitude_eq,
   forrelation1QueryAcceptProb_eq,
   forrelation1QueryAlg_acceptProb,
   fun hn => ⟨forrPMF_nonneg (by omega), forrPMF_sum_eq_one _,
     forrPMF_expect_forrelation_ge hn, quantum_forrelation_separation hn⟩⟩

/-! ## Pillar 2: Unconditional `AC⁰` Level-2 Fourier Tail Bounds & Pseudorandomness -/

/-- **Pillar 2 (`ac0_fourier_tail_pillar`):**
Bundles exact Boolean Fourier inversion, Parseval's identity, the Raz–Tal random-restriction shift
identity, exact decision-tree level-`k` `L₁` bounds, multi-round Håstad switching, unconditional
`AC⁰` level-2 Fourier tail bounds, `AC⁰` Forrelation pseudorandomness, and concrete Forrelation
promise counterexamples. -/
theorem ac0_fourier_tail_pillar :
    (∀ {α : Type} [Fintype α] [DecidableEq α] (f : (α → Bool) → ℝ) (x : α → Bool),
      ∑ S : Finset α, fourierCoeff f S * fourierChar S x = f x) ∧
    (∀ {α : Type} [Fintype α] [DecidableEq α] (f : (α → Bool) → ℝ) (w y : α → ℝ),
      multilinearExt f (fun a => w a + y a) =
        ∑ ρ : α → Option Bool,
          shiftRestrictPMF w ρ * multilinearExt (restrictFn f ρ) (fun a => 2 * y a)) ∧
    (∀ {m : Nat} (d : Nat) (t : DecisionTree m), t.depth ≤ d → ∀ k : Nat,
      fourierL1Level (fun x => boolToReal (t.eval x)) k ≤ (d.choose k : ℝ)) ∧
    (∀ {m d w S : Nat} (C : AC0Formula m),
      C.depth ≤ d → C.bottomWidth ≤ w → C.gateCount ≤ S →
      4 * (32 * switchingDepthParam d w S m) ^ d ≤ m →
      fourierL1Level (fun x => boolToReal (C.eval x)) 2 ≤ ac0L1Level2Bound d w S m) ∧
    (∀ {n d w S : Nat}, 2 ≤ n → ∀ (C : AC0Formula (2 * 2 ^ n)),
      C.depth ≤ d → C.bottomWidth ≤ w → C.gateCount ≤ S →
      4 * (32 * switchingDepthParam d w S (2 * 2 ^ n)) ^ d ≤ 2 * 2 ^ n →
      |(∑ fg : ForrCoord n → Bool, forrPMF n fg * boolToReal (evalAC0OnForr C fg)) -
          uniformExpect (fun fg : ForrCoord n → Bool => boolToReal (evalAC0OnForr C fg))| ≤
        8 * rtEps n * ac0L1Level2Bound d w S (2 * 2 ^ n) / Real.sqrt (2 ^ n : ℝ) +
          1 / (8 * Real.sqrt (2 ^ n : ℝ))) :=
  ⟨fun f x => fourier_inversion f x,
   fun f w y => multilinearExt_shift_eq_expect_restrict f w y,
   fun d t ht k => decisionTree_fourierL1Level_le d t ht k,
   fun C hd hw hS hm => ac0_fourier_l1_level2_bound C hd hw hS hm,
   fun hn C hd hw hS hm => raztal_ac0_fooling_forrelation hn C hd hw hS hm⟩

/-! ## Pillar 3: Furst–Saxe–Sipser Compilation & Oracle Separation `BQP^A ⊄ PH^A` -/

/-- **Pillar 3 (`raz_tal_separation_pillar`):**
Bundles the live `InPA`/`InNPA` embeddings into `InPHA`, the Furst–Saxe–Sipser `PH^A → AC⁰`
compiler, the global promise on `razTalOracle`, and the unconditional oracle separation
`InBQPA razTalOracle razTalLang ∧ ¬ InPHA razTalOracle razTalLang`. -/
theorem raz_tal_separation_pillar :
    (∀ {A L : Word → Bool}, InPA A L → InPHA A L) ∧
    (∀ {A L : Word → Bool}, InNPA A L → InPHA A L) ∧
    (∀ (e : Nat) (A_bg : Word → Bool) (n c_t d_t b : Nat) (isExist : Bool) (k : Nat) (acc : Word),
      let C := compileAlternating e A_bg n c_t d_t b isExist k acc
      C.depth ≤ k ∧
      C.bottomWidth ≤ altMaxFuel c_t d_t b k acc.length ∧
      C.gateCount ≤ (2 ^ (b + 1)) ^ k ∧
      (∀ slice : ForrCoord n → Bool,
        evalAC0OnForr C slice = true ↔
          evalAlternating (patchOracle A_bg n slice) e c_t d_t b isExist k acc)) ∧
    (∀ {n : Nat}, 2 ≤ n →
      rtEps n / 8 ≤ forrelationSlice n (oracleSlice razTalOracle n) ∨
      |forrelationSlice n (oracleSlice razTalOracle n)| ≤ rtEps n / 16) ∧
    (∃ (A : Word → Bool) (L : Word → Bool),
      InBQPA A L ∧ ¬ InPHA A L ∧ ¬ InPA A L ∧ ¬ InNPA A L) :=
  ⟨inPA_imp_inPHA,
   inNPA_imp_inPHA,
   ph_oracle_machine_to_ac0,
   razTalOracle_promise,
   raz_tal_oracle_separation_full⟩

/-! ## Pillar 4: Grand Cross-Repository Synthesis -/

/-- **Grand Atlas Theorem (`oracle_separation_bqp_ph_grand_atlas`):**
Unites the Raz–Tal unconditional oracle separation `∃ A L, InBQPA A L ∧ ¬ InPHA A L` with:
1. the exact 1-query quantum Forrelation circuit and `forrPMF` advantage (`quantum_forrelation_pillar`),
2. the unconditional `AC⁰` level-2 Fourier tail bound and Forrelation pseudorandomness
   (`ac0_fourier_tail_pillar`),
3. the Furst–Saxe–Sipser `PH^A → AC⁰` compiler and full separation witness
   (`raz_tal_separation_pillar`),
4. the classical `PARITY ∉ AC⁰` lower bound (`PNP.AC0ParityLowerBound.parity_not_in_AC0`),
5. the relativization / natural-proofs / algebrization three-barriers synthesis over the same
   physical `OracleTapeMachine` definitions (`PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis`),
   and
6. the `[propext, Quot.sound]` constructive circuit-lower-bound core
   (`PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`). -/
theorem oracle_separation_bqp_ph_grand_atlas :
    -- (1) Raz–Tal oracle separation `BQP^A ⊄ PH^A` (plus `¬ P^A`, `¬ NP^A`):
    (∃ (A : Word → Bool) (L : Word → Bool),
      InBQPA A L ∧ ¬ InPHA A L ∧ ¬ InPA A L ∧ ¬ InNPA A L) ∧
    -- (2) Exact 1-query quantum Forrelation acceptance probability & `forrPMF` advantage:
    ((∀ (n : Nat) (A : Word → Bool),
        algAcceptProb (forrelation1QueryAlg n) A =
          (1 + forrelationSlice n (oracleSlice A n)) / 2) ∧
      (∀ {n : Nat}, 2 ≤ n →
        rtEps n / 8 ≤
          (∑ fg : ForrCoord n → Bool, forrPMF n fg * forrelation1QueryAcceptProb n fg) -
            uniformExpect (forrelation1QueryAcceptProb n))) ∧
    -- (3) Unconditional `AC⁰` level-2 Fourier tail bound & Forrelation fooling:
    ((∀ {m d w S : Nat} (C : AC0Formula m),
        C.depth ≤ d → C.bottomWidth ≤ w → C.gateCount ≤ S →
        4 * (32 * switchingDepthParam d w S m) ^ d ≤ m →
        fourierL1Level (fun x => boolToReal (C.eval x)) 2 ≤ ac0L1Level2Bound d w S m) ∧
      (∀ {n d w S : Nat}, 2 ≤ n → ∀ (C : AC0Formula (2 * 2 ^ n)),
        C.depth ≤ d → C.bottomWidth ≤ w → C.gateCount ≤ S →
        4 * (32 * switchingDepthParam d w S (2 * 2 ^ n)) ^ d ≤ 2 * 2 ^ n →
        |(∑ fg : ForrCoord n → Bool, forrPMF n fg * boolToReal (evalAC0OnForr C fg)) -
            uniformExpect (fun fg : ForrCoord n → Bool => boolToReal (evalAC0OnForr C fg))| ≤
          8 * rtEps n * ac0L1Level2Bound d w S (2 * 2 ^ n) / Real.sqrt (2 ^ n : ℝ) +
            1 / (8 * Real.sqrt (2 ^ n : ℝ)))) ∧
    -- (4) Classical `PARITY ∉ AC⁰` companion (`PNP.AC0ParityLowerBound`):
    (∀ (d A k : Nat) (C : Nat → PNP.AC0ParityLowerBound.AC0Circuit),
      (∀ n, (C n).WellFormed) →
      (∀ n, (C n).varCount = n) →
      (∀ n, (C n).depth ≤ d) →
      (∀ n, (C n).gates.length ≤ A * (n + 2) ^ k) →
      ¬ (∀ n, ∀ x ∈ PNP.ConstructiveKarpLipton.wordsOfLen n,
        (C n).eval x = PNP.AC0ParityLowerBound.parityWord x)) ∧
    -- (5) Relativization / Algebrization `P^A` / `NP^A` oracle companions:
    ((∀ L : Word → Bool,
        InNPA PNP.CircuitClosureOracle.bstar L → InPA PNP.CircuitClosureOracle.bstar L) ∧
      (InNPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
        ¬ InPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle))) ∧
    -- (6) Constructive Shannon non-uniform lower bound (`diagonalHardLang ∉ P/poly`):
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) :=
  ⟨raz_tal_oracle_separation_full,
   ⟨forrelation1QueryAlg_acceptProb, quantum_forrelation_separation⟩,
   ⟨fun C hd hw hS hm => ac0_fourier_l1_level2_bound C hd hw hS hm,
    fun hn C hd hw hS hm => raztal_ac0_fooling_forrelation hn C hd hw hS hm⟩,
   PNP.AC0ParityLowerBound.parity_not_in_AC0,
   ⟨PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis.1.1,
    PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis.1.2.1⟩,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1⟩

end PNP.OracleSeparationBQPPHAtlas
