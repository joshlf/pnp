/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KRWBlockCompositionCore
import PNP.NearMaxCircuitAndLinearBounds
import PNP.BEGY19ParityKWConverseCore
import PNP.BEGY19BlockchainFeedbackCodingCore
import PNP.BEGY19BlockchainFeedbackTheorem
import PNP.BEGY19ConstAlphabetCodingTheorem
import PNP.BEGY19ConstAlphabetFormulaCore
import PNP.BEGY19ConstAlphabetFormulaTheorem
import PNP.KS25ShortCircuitResilientAtlas
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Optimal `(1/5)`-Short-Circuit Resilient De Morgan Formulas Atlas (`BEGY '19`)

This top-level atlas integrates the complete `BEGY '19` formalization—with zero direct
`import Mathlib.*` lines—for Mark Braverman, Klim Efremenko, Ran Gelles, and Michael A. Yitayew,
*"Optimal Short-Circuit Resilient Formulas"* (*CCC 2019*, LIPIcs Vol. 137, pp. 10:1–10:22,
`https://doi.org/10.4230/LIPIcs.CCC.2019.10`; full self-contained version `arXiv:1807.05014v2`,
`https://doi.org/10.48550/arXiv.1807.05014`), bridging optimal `(1/5 - 2ε)`-resilient
constant-fan-in De Morgan formulas and `PARITY_n` `1/5` KW/formula converse limits directly to
`KRWBlockCompositionCore`, `KS25ShortCircuitResilientAtlas` (formulas vs. `E_Θ`/`Ξ_Θ` DAGs),
`NearMaxCircuitAndLinearBounds` (`U_2`/`B_2`), and the repository's four complexity barriers:

1. **Complete `BEGY '19` Short-Circuit Resilient Suite
   (`begy19_complete_short_circuit_resilient_suite`, Peano-Free):**
   Unites Pillars 1–4 across interactive feedback protocols (`Claim 3.1`, repaired `Claim 3.3`,
   `Theorem 3.4`), binary blockchain feedback coding (`Lemmas 4.1–4.2`, repaired `Lemma 4.3` /
   `Claim 4.4`, `Theorem 4.7`, `Proposition 4.9`), constant-alphabet coding (`chooseSmallC`,
   `begy_lemma_5_2_encoding_bound`, `Theorem 5.3`), and constant-fan-in formulas (`Lemmas 6.3–6.4`,
   `Props 6.5–6.6`, `Theorem 6.7` / `Theorem 1.2`, `Corollary 6.8`, `Props 6.9–6.10`, Appendix A
   `Claim A.2` / `Theorem A.3`, and main **`Theorem 6.11` / `Theorem 1.1`**).
2. **Published Proof Repairs & Kernel-Verified Finite Witnesses
   (`begy19_published_proof_repairs_and_concrete_witnesses`, Peano-Free):**
   Certifies all six formal proof-repair counterexamples (`[BEGY-E1]`–`[BEGY-E6]`) together with
   concrete `decide` witnesses `P06` (`108 = 27 × 4` `XOR₂`) and `P07` (`AND₂` DP reachability).
3. **Peano-Free Live Formulas, `KS '25` DAGs, `U_2`/`B_2`, & Four-Barrier Bridge
   (`begy19_peano_free_formulas_dags_circuits_and_barriers_bridge`, Zero Peano Assumption):**
   Connects `BEGY '19` directly to `SpiraFormulaBalancing` (`KRWBlockCompositionCore`),
   `KS25ShortCircuitResilientAtlas` (`Theorem 3.6` / `Theorem 3.7` `E_Θ`-DAGs vs. `BEGY '19`
   optimal `1/5` formulas and `PARITY_n` `2^(Φ.depth / 5)` formula-size separation),
   `NearMaxCircuitAndLinearBounds` (`U_2` `3n - 3`, `B_2` `2n - 3`), relativization/algebrization,
   natural proofs, constructive separations, and `V⁰` circuit-lower-bound unprovability.
4. **Isolated Arithmetic-Consistency Capstone
   (`begy19_optimal_short_circuit_and_barrier_capstone`):**
   Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` exclusively to this
   capstone uniting `BEGY '19` `Theorems 1.1 / 1.2 / 6.11` with `KS25ShortCircuitResilientAtlas`
   and `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`.
-/

set_option autoImplicit false

namespace PNP.BEGY19OptimalShortCircuitAtlas

open Classical
open PNP.FiniteSearch (Assignment)
open PNP.XORCommFourierSparsityCore (f2Dot)
open PNP.KRWBlockCompositionCore
  (DeMorganFormula CommProtocol spira_deMorgan_balance deMorganToKW_solves)
open PNP.NearMaxCircuitAndLinearBounds (B2Circuit ComputesB2Slice parity mod3Eq)
open PNP.BEGY19ParityKWConverseCore hiding Party
open PNP.BEGY19BlockchainFeedbackCodingCore
open PNP.BEGY19RepairedNextEpochsCore
open PNP.BEGY19RepairedNextEpochs
open PNP.BEGY19BlockchainFeedbackTheorem
open PNP.BEGY19ConstAlphabetCodingTheorem
open PNP.BEGY19ConstAlphabetFormulaCore
open PNP.BEGY19ConstAlphabetFormulaTheorem
open PNP.KS25CircuitDagBridgeCore
open PNP.KS25ConfidencePotentialCore
open PNP.KS25ResilientDagProtocolTheorem
open PNP.KS25ShortCircuitResilientAtlas
open PNP.SecondOrderBoundedArith
open PNP.VTC0AndVNC1KPTWitnessing
open PNP.ParisWilkieAC0FregeIndependence
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.GrandBarrierSynthesis hiding Word

/-! ## Section 1: Complete `BEGY '19` Short-Circuit Resilient Suite (Peano-Free) -/

/-- **Complete `BEGY '19` Short-Circuit Resilient Formulas & Interactive Coding Suite (Peano-Free):**
Bundles all four formalization pillars across `§3`–`§6` and `Appendix A`:
1. **`§3` Parity KW Converse:** `claim_3_1_dot_one`, `claim_3_1_dot_zero`, `claim_3_3_repaired`,
   and `begy_theorem_3_4` / `begy_theorem_3_4_exec`;
2. **`§4` Blockchain Feedback Coding:** `begy_lemma_4_1`, `begy_lemma_4_2`, `begy_lemma_4_3_repaired`,
   `begy_claim_4_4_repaired`, `begy_theorem_4_7_eps`, and `begy_proposition_4_9_rel`;
3. **`§5` Constant-Alphabet Feedback Coding:** `begy_lemma_5_2_encoding_bound`, `chooseSmallC_ge_four`,
   `chooseSmallC_mul_bound`, `begy_theorem_5_3`, and `begy_theorem_5_3_eps`;
4. **`§6` & `App. A` Resilient Formulas:** `begy_lemma_6_3`, `begy_lemma_6_4`, `begy_prop_6_5`,
   `begy_prop_6_6`, `begy_theorem_6_7`, `begy_theorem_1_2`, `begy_corollary_6_8`, `commToBinAlt_spec`,
   `begy_prop_6_9_and_lemma_6_10`, `begy_claim_A_2`, `begy_theorem_A_3`, **`begy_theorem_6_11`**,
   and **`begy_theorem_1_1`**. -/
theorem begy19_complete_short_circuit_resilient_suite :
    -- (1) §3 GF(2) Orthogonal-Complement Lemma, Repaired Claim 3.3, & Theorem 3.4 Converse:
    ((∀ {n : Nat} (Y : Finset (Assignment n)),
        2 ^ (n / 2) + n / 2 + 2 ≤ Y.card →
        ∃ y₁ ∈ Y, ∃ y₂ ∈ Y, y₁ ≠ y₂ ∧ f2Dot y₁ y₂ = true) ∧
      (∀ {n : Nat} (Y : Finset (Assignment n)),
        2 ^ ((n + 1) / 2) + (n + 1) / 2 + 2 ≤ Y.card →
        ∃ y₁ ∈ Y, ∃ y₂ ∈ Y, y₁ ≠ y₂ ∧ f2Dot y₁ y₂ = false) ∧
      (∀ {n : Nat} {Sigma : Type} [Fintype Sigma] [DecidableEq Sigma]
        (_hn : 13 ≤ n) (_hsigma : 1 ≤ Fintype.card Sigma)
        (π : FeedbackProto (Assignment n) (Assignment n) Sigma (Fin n)),
        5 ∣ π.depth → (2 * Fintype.card Sigma) ^ (6 * π.depth) < 2 ^ (5 * n) →
        ¬ π.SolvesRelDespite (kwParGame n) (π.depth / 5) (π.depth / 5) ∧
        ¬ π.SolvesRelExecDespite (kwParGame n) (π.depth / 5) (π.depth / 5))) ∧
    -- (2) §4 Blockchain Feedback Coding (`Algorithm 1`, `Claim 4.4`, `Thm 4.7`, `Prop 4.9`):
    ((∀ (thresh : Nat) {n : Nat} (hist : List (Alg1Entry n)),
        HistFollowsNext thresh hist → ∀ r ≤ hist.length,
        let sc := alg1SkipCounts thresh (hist.take r)
        2 * countParty .alice (hist.take r) + sc.1 + 4 ≥ r + sc.2) ∧
      (∀ {X Y Out : Type} (π₀ : BinAltProto X Y Out) (m : Nat), max π₀.len 1 ≤ m →
        (alg1ToFeedbackProto π₀ m).depth = 5 * m ∧
        (alg1ToFeedbackProto π₀ m).SolvesRelDespite
          (fun x y hist => sharedDecode π₀ x y hist = (π₀.run x y, π₀.run x y))
          (m - max π₀.len 1) (m - max π₀.len 1))) ∧
    -- (3) §5 Constant-Alphabet Coding (`chooseSmallC`, `Lem 5.2`, `Thm 5.3`):
    ((∀ (C t : Nat), 4 ≤ C → C ≤ t → C * (Nat.log C t + 1) ≤ 2 * t) ∧
      (∀ {a b : Nat}, 1 ≤ a → 10 * a ≤ b →
        4 ≤ chooseSmallC a b ∧ 4 * b ≤ a * chooseSmallC a b) ∧
      (∀ {a b : Nat}, 1 ≤ a → 10 * a ≤ b →
        ∀ {X Y Out : Type} (π₀ : BinAltProto X Y Out) (m : Nat),
          max π₀.len 1 ≤ 5 * a * m / b → ∀ cA cB : Nat,
          cA ≤ (b - 10 * a) * m / b → cB ≤ (b - 10 * a) * m / b →
          let C := chooseSmallC a b
          let hC := chooseSmallC_ge_four a b
          Fintype.card (SmallMsg C) = (C + 1) * 4 * (C + 3) ∧
          (alg34ToFeedbackProto hC π₀ m).depth = 5 * m ∧
          (alg34ToFeedbackProto hC π₀ m).SolvesRelDespite
            (fun x y hist => sharedDecodeSmall hC π₀ x y hist = (π₀.run x y, π₀.run x y))
            cA cB)) ∧
    -- (4) §6 & Appendix A (`Lem 6.3–6.4`, `Props 6.5–6.6`, `Thm 6.7 / 1.2`,
    --     `Cor 6.8`, `Props 6.9–6.10`, `App. A`, `Thm 6.11 / 1.1`):
    ((∀ {n : Nat} (Φ : KFormula n) (E : KNoise) (x : Assignment n),
        (Φ.evalErr (KNoise.orPart Φ E) x = true → Φ.evalErr E x = true) ∧
        (Φ.evalErr E x = true → Φ.evalErr (KNoise.andPart Φ E) x = true)) ∧
      (∀ {n : Nat}, 0 < n → ∀ (Φ : KFormula n) (f : Assignment n → Bool) (a b : Nat),
        Φ.ComputesDespite f a b →
        ∃ π : FeedbackProto (Assignment n) (Assignment n) (Fin (max 1 Φ.maxFanIn)) (Fin n),
          π.depth ≤ Φ.depth ∧ π.SolvesRelDespite (kwFuncRel f) a b) ∧
      (∀ {n : Nat}, 13 ≤ n → ∀ (Φ : KFormula n),
        (2 * max 1 Φ.maxFanIn) ^ (6 * Φ.depth + 24) < 2 ^ (5 * n) →
        ¬ Φ.ComputesDespite vecParity ((Φ.depth + 4) / 5) ((Φ.depth + 4) / 5)) ∧
      (∀ {n : Nat}, 13 ≤ n → ∀ (F : DeMorganFormula n),
        (KFormula.ofDeMorgan F).ComputesDespite vecParity ((F.depth + 4) / 5) ((F.depth + 4) / 5) →
        5 * n ≤ 12 * F.depth + 48) ∧
      (∀ {n : Nat}, 2 ≤ n → ∀ (Φ : KFormula n),
        Φ.NonDegenerate → Φ.ComputesDespite vecParity (Φ.depth / 5) (Φ.depth / 5) →
        2 ^ (Φ.depth / 5) ≤ Φ.leafSize) ∧
      (∀ {n : Nat} {Sigma : Type} [DecidableEq Sigma] [Fintype Sigma] [Nonempty Sigma]
        (f : Assignment n → Bool) (a b : Nat)
        (π : FeedbackProto (Assignment n) (Assignment n) Sigma (Fin n)),
        π.SolvesRelDespite (kwFuncRel f) a b →
        let Φ := feedbackProtoToKFormula f a b π
        Φ.depth ≤ π.depth ∧ Φ.leafSize ≤ (Fintype.card Sigma) ^ π.depth ∧
        Φ.maxFanIn ≤ Fintype.card Sigma ∧ (2 ≤ Fintype.card Sigma → Φ.NonDegenerate) ∧
        Φ.ComputesDespite f a b) ∧
      (∀ {n : Nat} (Φ : KFormula n) (a b : Nat),
        (∀ p : GatePath, Φ.ReachAny a b p = true ↔
          ∃ (x : Assignment n) (E : KNoise), Φ.IsBudget E a b ∧ Φ.ExecReaches E x p) ∧
        (∀ (E : KNoise) (x : Assignment n), Φ.IsBudget E a b →
          (Φ.pruneUnreachable a b).evalErr E x = Φ.evalErr E x)) ∧
      (∀ {a b : Nat}, 1 ≤ a → 10 * a ≤ b →
        let C := chooseSmallC a b
        let k_eps := (C + 1) * 4 * (C + 3)
        ∃ A_eps E_eps : Nat,
          ∀ {n : Nat} (F₀ : DeMorganFormula n),
            ∃ Φ : KFormula n,
              Φ.NonDegenerate ∧ Φ.maxFanIn ≤ k_eps ∧
              Φ.depth ≤ b * (12 * Nat.log2 (3 * F₀.leafSize + 2) + 8) / a + 5 ∧
              Φ.leafSize ≤ A_eps * (3 * F₀.leafSize + 2) ^ E_eps ∧
              Φ.ComputesDespite F₀.eval (((b - 10 * a) * Φ.depth) / (5 * b))
                (((b - 10 * a) * Φ.depth) / (5 * b))) ∧
      (∀ k : Nat,
        let b := 10 * (k + 1)
        let C := chooseSmallC 1 b
        ∃ A_k E_k : Nat,
          ∀ {n : Nat} (F₀ : DeMorganFormula n),
            ∃ Φ : KFormula n,
              Φ.NonDegenerate ∧ Φ.maxFanIn ≤ (C + 1) * 4 * (C + 3) ∧
              Φ.depth ≤ b * (12 * Nat.log2 (3 * F₀.leafSize + 2) + 8) + 5 ∧
              Φ.leafSize ≤ A_k * (3 * F₀.leafSize + 2) ^ E_k ∧
              Φ.ComputesDespite F₀.eval (((b - 10) * Φ.depth) / (5 * b))
                (((b - 10) * Φ.depth) / (5 * b)))) := by
  refine ⟨⟨fun Y hc => claim_3_1_dot_one Y hc,
           fun Y hc => claim_3_1_dot_zero Y hc,
           fun hn hs π hd hb => ⟨begy_theorem_3_4 hn hs π hd hb,
             begy_theorem_3_4_exec hn hs π hd hb⟩⟩,
         ⟨fun thresh _ hist hfol r hr => begy_lemma_4_3_repaired thresh hist hfol hr,
           fun {X Y Out} π₀ m hm =>
             ⟨(begy_proposition_4_9 π₀ m hm).1, begy_proposition_4_9_rel π₀ m hm⟩⟩,
         ⟨fun C t hC ht => begy_lemma_5_2_encoding_bound C t hC ht,
           fun {a b} ha _ => ⟨chooseSmallC_ge_four a b, chooseSmallC_mul_bound ha⟩,
           fun {a b} ha hab {X Y Out} π₀ m hpm cA cB hcA hcB =>
             begy_theorem_5_3_eps ha hab π₀ m hpm cA cB hcA hcB⟩,
         ⟨fun Φ E x => begy_lemma_6_3 Φ E x,
           fun hn Φ f a b hc => begy_prop_6_5 hn Φ f a b hc,
           fun hn Φ hb => begy_theorem_6_7 hn Φ hb,
           fun hn F hc => begy_theorem_1_2 hn F hc,
           fun hn Φ hnd hc => begy_corollary_6_8 hn Φ hnd hc,
           fun f a b π hsol => begy_prop_6_9_and_lemma_6_10 f a b π hsol,
           fun Φ a b => begy_theorem_A_3 Φ a b,
           fun ha hab => begy_theorem_6_11 ha hab,
           fun k => begy_theorem_1_1 k⟩⟩

/-! ## Section 2: Published Proof Repairs & Kernel-Verified Witnesses (Peano-Free) -/

/-- **Kernel-Verified `BEGY '19` Published-Proof Repairs & Concrete Finite Witnesses (Peano-Free):**
Certifies every repaired proof flaw (`[BEGY-E1]`–`[BEGY-E6]`) and concrete DP/KLR witness (`P06`, `P07`):
1. **`[BEGY-E6]`:** `begy_e6_counterexample` (`0000 / 1100 / 0011` refutes `x'_i = x_i`, validates `makeConfusedX'`);
2. **`[BEGY-E3]`:** `begy_e3_n9_cube_counterexample`, `begy_e3_n12_averaging_counterexample`,
   `begy_e3_n10_cube_threshold`, and `begy_e3_n13_averaging_threshold`;
3. **`[BEGY-E1]`:** `begy_e1_n51_counterexample` (`Remark 2` requires `- 4` slack at `n = 51`);
4. **`[BEGY-E5]`:** `begy_claim_4_4_naive_counterexample`, `begy_e5_n50_eq5_counterexample`,
   `begy_e5b_2_over_11_counterexample` (refuting literal `2/11` `Claim 4.4`);
5. **`[BEGY-E2]`:** `begy_e2_encoding_witness` (`C = 4, t = 16` takes `3` digits `[1, 0, 0]`);
6. **`[BEGY-E4a/b]`:** `begy_e4_counterexamples_and_repairs` (`(j_start, val)` + feedback-gated `work_stack`);
7. **`P06`:** `begy_p06_klr_xor2_witness` (`108 = 27 × 4` `XOR₂` evaluation of `Lemma 6.3`);
8. **`P07`:** `begy_p07_reach_and2_witness` (`AND₂` DP reachability at `(0, 0)` vs `(1, 0)`). -/
theorem begy19_published_proof_repairs_and_concrete_witnesses :
    -- (1) [BEGY-E6]: Claim 3.3 4-bit counterexample (0000, 1100, 0011):
    (buggyConfusedX' begyE6_x begyE6_y begyE6_y' = begyE6_x ∧
      (∀ i : Fin 4, ¬(makeConfusedX' begyE6_x begyE6_y begyE6_y' i ≠ begyE6_y i ∧
        begyE6_x i ≠ begyE6_y i)) ∧
      (∀ i : Fin 4, ¬(makeConfusedX' begyE6_x begyE6_y begyE6_y' i ≠ begyE6_y' i ∧
        begyE6_x i ≠ begyE6_y' i))) ∧
    -- (2) [BEGY-E3]: n=9, n=12 threshold counterexamples + n≥10 / n≥13 threshold proofs:
    ((7 ^ 3 < 2 ^ 9 ∧ upsilonUpper 9 * 7 = 266 ∧ 2 ^ (9 - 1) = 256 ∧ 256 < 266) ∧
      (15 ^ 3 < 2 ^ 12 ∧ upsilonExact 12 * 15 = 1080 ∧ 2 ^ (12 - 2) = 1024 ∧ 1024 < 1080) ∧
      (∀ {n m : Nat}, 10 ≤ n → m ^ 3 < 2 ^ n → upsilonUpper n * m ≤ 2 ^ (n - 1)) ∧
      (∀ {n m : Nat}, 13 ≤ n → m ^ 3 < 2 ^ n → upsilonExact n * m ≤ 2 ^ (n - 2))) ∧
    -- (3) [BEGY-E1]: Remark 2 n=51 counterexample (26 * 2 ≠ 51 - 25 + 25):
    (2 * 26 ≠ 51 - 25 + 25 ∧ 2 * 26 + 4 ≥ 51 - 25 + 25) ∧
    -- (4) [BEGY-E5]: Naive Claim 4.4, n=50 Eq. (5), & 2/11 > 1/6 failure witnesses:
    ((∃ claim44BadHist : List (Alg1Entry 20),
        claim44BadHist.length = 20 ∧ HistFollowsNext 4 claim44BadHist ∧
        (alg1SkipCounts 4 claim44BadHist).2 = 4 ∧
        (alg1SkipCounts 4 claim44BadHist).2 < 4 + 1) ∧
      (¬ (16 ≤ 2 * 10 - 7 + 2) ∧
        ¬ (2 * (10 - (7 + 3)) ≥ 3 * 2 - 4) ∧
        2 * (26 - (10 - 2) - (7 + 3)) ≥ 3 * 2 - 4 ∧
        1 ≤ 3 * 2 - 4) ∧
      (∃ (π₀ : BinAltProto Unit Unit Bool) (hist : List (Alg1Entry 110)),
        let m := 22
        let cA := countPredUp (fun r => decide (speakerAt? hist r = some .alice) &&
          !isUncorruptedAlice π₀ () hist r) (5 * m)
        let cB := countPredUp (fun r => decide (speakerAt? hist r = some .bob) &&
          !isUncorruptedBob π₀ () hist r) (5 * m)
        let u0 := largestUnc (isUncorruptedAlice π₀ () hist)
          (parseChain .alice hist (bestPrefixIndex .alice hist))
        let v0 := largestUnc (isUncorruptedBob π₀ () hist)
          (parseChain .bob hist (bestPrefixIndex .bob hist))
        hist.length = 5 * m ∧ HistFollowsNext m hist ∧ cA = 20 ∧ cB = 20 ∧
        cA * 11 = 2 * hist.length ∧ cB * 11 = 2 * hist.length ∧
        cA + π₀.len ≤ m ∧ cB + π₀.len ≤ m ∧ u0 = 109 ∧ v0 = 73 ∧
        (impliedTranscript π₀ () () hist (min u0 v0)).length < π₀.len ∧
        sharedDecode π₀ () () hist ≠ (π₀.run () (), π₀.run () ()))) ∧
    -- (5) [BEGY-E2] & [BEGY-E4a/b]: Encoding base-4 t=16 witness & frame/stack repairs:
    ((Nat.log 4 16 = 2 ∧ (digitsBasePos 4 (by omega) 16).length = 3 ∧
        (digitsBasePos 4 (by omega) 16).map Fin.val = [1, 0, 0] ∧
        fromDigitsBase 4 (digitsBasePos 4 (by omega) 16) = 16) ∧
      (∃ (dummyBinProto : BinAltProto Unit Unit Bool)
          (traceE4a traceE4aNested traceE4b : List (SmallEntry 4)),
        parseSmallChain .alice traceE4a 9 = [9, 1] ∧
        parseSmallFromBuggy .alice traceE4a 9 = [9, 2] ∧
        effectiveAddressSmall .alice traceE4aNested 10 = some (6, 5) ∧
        parseSmallChain .alice traceE4aNested 11 = [11, 1] ∧
        parseSmallFromBuggy .alice traceE4aNested 11 = [11] ∧
        (smallPartyStateAux le_rfl dummyBinProto .alice
          (dummyBinProto.aliceBit ()) traceE4b 7).pendingStack = [] ∧
        (smallPartyStateAuxUngated le_rfl dummyBinProto .alice
          (dummyBinProto.aliceBit ()) traceE4b 7).pendingStack ≠ [])) ∧
    -- (6) P06 (108-evaluation XOR₂ KLR monotonicity) & P07 (AND₂ Appendix A DP):
    ((∃ xor2AllNoises : List KNoise,
        xor2AllNoises.length = 27 ∧
        (PNP.MonotoneKWAndRazborovBarrier.allAssignments 2).length = 4 ∧
        (xor2AllNoises.all fun E =>
          (PNP.MonotoneKWAndRazborovBarrier.allAssignments 2).all fun x =>
            (!xor2Formula.evalErr (KNoise.orPart xor2Formula E) x || xor2Formula.evalErr E x) &&
            (!xor2Formula.evalErr E x ||
              xor2Formula.evalErr (KNoise.andPart xor2Formula E) x)) = true) ∧
      (and2Formula.ReachAny 0 0 [0, 0] = false ∧ and2Formula.ReachAny 0 0 [0, 1] = true ∧
        and2Formula.ReachAny 0 0 [1, 0] = false ∧ and2Formula.ReachAny 0 0 [1, 1] = true ∧
        and2Formula.ReachAny 1 0 [0, 0] = true ∧ and2Formula.ReachAny 1 0 [0, 1] = true ∧
        and2Formula.ReachAny 1 0 [1, 0] = true ∧ and2Formula.ReachAny 1 0 [1, 1] = true)) :=
  ⟨⟨begy_e6_counterexample.1, begy_e6_counterexample.2.2.1, begy_e6_counterexample.2.2.2⟩,
   ⟨⟨begy_e3_n9_cube_counterexample.1, begy_e3_n9_cube_counterexample.2.1,
      begy_e3_n9_cube_counterexample.2.2.1, begy_e3_n9_cube_counterexample.2.2.2.1⟩,
     ⟨begy_e3_n12_averaging_counterexample.1, begy_e3_n12_averaging_counterexample.2.1,
      begy_e3_n12_averaging_counterexample.2.2.1, begy_e3_n12_averaging_counterexample.2.2.2.1⟩,
     fun hn hm => begy_e3_n10_cube_threshold hn hm,
     fun hn hm => begy_e3_n13_averaging_threshold hn hm⟩,
   begy_e1_n51_counterexample,
   ⟨⟨_, begy_claim_4_4_naive_counterexample.1, begy_claim_4_4_naive_counterexample.2.1,
      begy_claim_4_4_naive_counterexample.2.2.2.2.2.1,
      by have h := begy_claim_4_4_naive_counterexample; omega⟩,
     begy_e5_n50_eq5_counterexample,
     ⟨_, _, begy_e5b_2_over_11_counterexample⟩⟩,
   ⟨⟨begy_e2_encoding_witness.1, begy_e2_encoding_witness.2.1,
      begy_e2_encoding_witness.2.2.1, begy_e2_encoding_witness.2.2.2.1⟩,
     ⟨_, _, _, _, begy_e4_counterexamples_and_repairs⟩⟩,
   ⟨⟨_, begy_p06_klr_xor2_witness⟩, begy_p07_reach_and2_witness⟩⟩

/-! ## Section 3: Peano-Free Live Formulas, `KS '25` DAGs, `U_2`/`B_2`, & Four-Barrier Bridge -/

/-- **Peano-Free Live Bridges: Spira Formulas, `KS '25` Resilient `NC` DAGs, `U_2`/`B_2` Linear
Lower Bounds, & Four Complexity Barriers (Zero Peano Assumption):**
1. **`KRWBlockCompositionCore` (`Spira + KW`):** live `spira_deMorgan_balance` and
   `deMorganToKW_solves` feeding `BEGY '19` formula compilation;
2. **`KS25ShortCircuitResilientAtlas` (Formulas vs. DAGs):** pairs the `KS '25` quasi-polynomial-free
   `s^{O(c log c)}` `Ξ_Θ`-DAGs and `E_Θ`-circuits (`ks25_complete_short_circuit_resilient_suite`)
   with `BEGY '19`'s optimal `(1/5 - 2ε)` De Morgan formulas (`begy_theorem_6_11`) and exponential
   `2^(Φ.depth / 5)` formula-size separation on `PARITY_n` (`begy_corollary_6_8` & `begy_theorem_1_2`);
3. **`NearMaxCircuitAndLinearBounds` & Four Barriers (`Peano`-free):** imports
   `ks25_peano_free_b2circuit_and_four_barriers_bridge` directly (`U_2` `3n - 3`, `B_2` `2n - 3`,
   Baker–Gill–Solovay + Aaronson–Wigderson algebrization, Razborov–Rudich natural proofs,
   constructive separations, and `V⁰` witnessed circuit-LB unprovability). -/
theorem begy19_peano_free_formulas_dags_circuits_and_barriers_bridge :
    -- (1) Spira De Morgan formula balancing + KW equivalence (KRWBlockCompositionCore):
    ((∀ {n : Nat} (φ : DeMorganFormula n),
        ∃ ψ : DeMorganFormula n,
          ψ.depth ≤ 6 * Nat.log2 (3 * φ.leafSize + 2) + 4 ∧
          ψ.leafSize ≤ 6 * (3 * φ.leafSize + 1) ^ 4 ∧
          ∀ x : Assignment n, ψ.eval x = φ.eval x) ∧
      (∀ {n : Nat} (hn : 0 < n) (φ : DeMorganFormula n),
        PNP.KRWBlockCompositionCore.SolvesKW
          (PNP.KRWBlockCompositionCore.deMorganToKW hn φ) φ.eval)) ∧
    -- (2) BEGY '19 optimal 1/5 formula impossibility + exponential PARITY separation vs KS '25 DAGs:
    ((∀ {n : Nat}, 13 ≤ n → ∀ F : DeMorganFormula n,
        (KFormula.ofDeMorgan F).ComputesDespite vecParity ((F.depth + 4) / 5) ((F.depth + 4) / 5) →
        5 * n ≤ 12 * F.depth + 48) ∧
      (∀ {n : Nat}, 2 ≤ n → ∀ Φ : KFormula n,
        Φ.NonDegenerate → Φ.ComputesDespite vecParity (Φ.depth / 5) (Φ.depth / 5) →
        2 ^ (Φ.depth / 5) ≤ Φ.leafSize) ∧
      (∀ {n : Nat} {V₀ : Type} [Fintype V₀] [DecidableEq V₀] {f : KSInput n → Bool} {c₀ : Nat},
        0 < n → ∀ (C₀ : KSCircuit n V₀),
        C₀.Computes f → C₀.maxFanIn ≤ 2 → 2 ≤ c₀ →
        C₀.depth < (Nat.log 2 C₀.size) ^ (c₀ - 1) →
        let Θ := ksTheta (ksBase C₀.size) (c₀ + 2)
        1 ≤ Θ ∧
        ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (C : KSCircuit n W),
          C.ComputesDespiteETheta f Θ ∧
          C.depth ≤ 300 * (c₀ + 2) * Θ ∧
          C.size ≤ 2 * ksPolySizeBound (c₀ + 2) C₀.size ∧
          C.maxFanIn ≤ 2)) ∧
    -- (3) Native B2Circuit/U_2 linear lower bounds & four complexity barriers (Peano-free):
    ((∀ (n : Nat) (C : B2Circuit),
        C.WellFormed → C.IsU2 → ComputesB2Slice C parity n → C.size ≥ 3 * n - 3) ∧
      (∀ (n : Nat) (C : B2Circuit),
        C.WellFormed → ComputesB2Slice C mod3Eq n → C.size ≥ 2 * n - 3) ∧
      (∀ (lenTerm : NumTerm) (fBit : SigmaB0Form),
        (∀ n : Nat,
          let N := n + (5 * n + 1) + 2 + circuitEncLen n (5 * n + 1)
          n + (5 * n + 1) ≤ lenTerm.evalLen (fun _ => 0) (singleLen N)) →
        IsEmpty (V0CalcProof [] []
          [.bExStr 1 lenTerm
            (PNP.PichVTC0AndVNC1Unprovability.witnessedCircuitLBMatrix fBit)]))) :=
  ⟨⟨fun φ => spira_deMorgan_balance φ, fun hn φ => deMorganToKW_solves hn φ⟩,
   ⟨fun hn F hc => begy_theorem_1_2 hn F hc,
    fun hn Φ hnd hc => begy_corollary_6_8 hn Φ hnd hc,
    fun hn C₀ hcomp hfan hc₀ hdep => by
      obtain ⟨h1, ⟨W, hfw, hdeq, C, hc1, hc2, hc3, hc4, _⟩⟩ :=
        ks25_complete_short_circuit_resilient_suite.2.2.2.1 hn C₀ hcomp hfan hc₀ hdep
      exact ⟨h1, W, hfw, hdeq, C, hc1, hc2, hc3, hc4⟩⟩,
   ⟨ks25_peano_free_b2circuit_and_four_barriers_bridge.1.1,
    ks25_peano_free_b2circuit_and_four_barriers_bridge.1.2,
    ks25_peano_free_b2circuit_and_four_barriers_bridge.2.2.2⟩⟩

/-! ## Section 4: Isolated Arithmetic-Consistency Capstone -/

/-- **`BEGY '19` Optimal `(1/5 - 2ε)` Short-Circuit Resilient Formulas, `KS '25` `NC` Circuits,
& Four-Barrier Complexity Capstone (Isolated `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`):**
Isolates the Peano arithmetic consistency assumption strictly to this final capstone uniting:
1. `BEGY '19` `Theorem 6.11` / `Theorem 1.1` (`(1/5 - 2ε)`-resilient constant-fan-in formulas),
   `Theorem 1.2` / `Corollary 6.8` (optimal `1/5` `PARITY_n` converse), and all 6 repaired proof
   witnesses (`begy19_published_proof_repairs_and_concrete_witnesses`);
2. `KS '25` short-circuit resilient `NC` DAGs and circuits (`ks25_short_circuit_resilient_and_barrier_capstone`);
3. The repository's four-barrier & escape-route synthesis (`four_barrier_and_escape_route_synthesis`). -/
theorem begy19_optimal_short_circuit_and_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Headline BEGY '19 Theorems 6.11 / 1.1 & Converse Theorems 1.2 / 6.8:
    ((∀ {a b : Nat}, 1 ≤ a → 10 * a ≤ b →
        let C := chooseSmallC a b
        let k_eps := (C + 1) * 4 * (C + 3)
        ∃ A_eps E_eps : Nat,
          ∀ {n : Nat} (F₀ : DeMorganFormula n),
            ∃ Φ : KFormula n,
              Φ.NonDegenerate ∧ Φ.maxFanIn ≤ k_eps ∧
              Φ.depth ≤ b * (12 * Nat.log2 (3 * F₀.leafSize + 2) + 8) / a + 5 ∧
              Φ.leafSize ≤ A_eps * (3 * F₀.leafSize + 2) ^ E_eps ∧
              Φ.ComputesDespite F₀.eval (((b - 10 * a) * Φ.depth) / (5 * b))
                (((b - 10 * a) * Φ.depth) / (5 * b))) ∧
      (∀ {n : Nat}, 13 ≤ n → ∀ F : DeMorganFormula n,
        (KFormula.ofDeMorgan F).ComputesDespite vecParity ((F.depth + 4) / 5) ((F.depth + 4) / 5) →
        5 * n ≤ 12 * F.depth + 48) ∧
      (∀ {n : Nat}, 2 ≤ n → ∀ Φ : KFormula n,
        Φ.NonDegenerate → Φ.ComputesDespite vecParity (Φ.depth / 5) (Φ.depth / 5) →
        2 ^ (Φ.depth / 5) ≤ Φ.leafSize)) ∧
    -- (2) KS '25 resilient NC DAG / circuit & four-barrier capstone (isolated Peano consistency):
    ((FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar) ∧
      (∃ p₁ p₂ : BinaryMachine.Program,
        (∀ (x : GrandBarrierSynthesis.Word) (m T : Nat) (w : GrandBarrierSynthesis.Word),
          w.length = m →
          BinaryMachine.evaluate p₁ (x ++ w) T = BinaryMachine.evaluate p₂ (x ++ w) T) ∧
        (∀ (x : GrandBarrierSynthesis.Word) (m T : Nat),
          SATCertificate.compileTableauWord p₁ x m T ≠
            SATCertificate.compileTableauWord p₂ x m T)) ∧
      (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
        PNP.NaturalProofsBarrier.UsefulAgainstBitSize
          (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
        (∀ n : Nat, S n + 1 ≤ 2 ^ n →
          PNP.NaturalProofsBarrier.uniformHits
            (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1)) ∧
      (∀ (p : BinaryMachine.Program) (x : GrandBarrierSynthesis.Word) (m T : Nat),
        20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
          (SATCertificate.compileTableauFormula p x m T)).card ∧
        200 * T ^ 4 ≤ (SATCertificate.compileTableauWord p x m T).length) ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
          False)) :=
  let hks := ks25_short_circuit_resilient_and_barrier_capstone
  ⟨⟨fun ha hab => begy_theorem_6_11 ha hab,
    fun hn F hc => begy_theorem_1_2 hn F hc,
    fun hn Φ hnd hc => begy_corollary_6_8 hn Φ hnd hc⟩,
   hks.2⟩

end PNP.BEGY19OptimalShortCircuitAtlas
