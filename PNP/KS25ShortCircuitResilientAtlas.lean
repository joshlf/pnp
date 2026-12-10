/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KS25CircuitDagBridgeCore
import PNP.KS25DagTrimmingCore
import PNP.KS25DagTrimmingAndB2BinarizationCore
import PNP.KS25ConfidencePotentialCore
import PNP.KS25ConfidenceAndSimulationCore
import PNP.KS25TraceAndIntervalCore
import PNP.KS25BackIntervalAnalysisCore
import PNP.KS25ResilientDagProtocolTheorem
import PNP.NearMaxCircuitAndLinearBounds
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Polynomial Size, Short-Circuit Resilient Circuits for `NC` Atlas (KS '25)

This top-level atlas integrates the complete eight-module mechanization—with zero direct
`import Mathlib.*` lines—for Yael Tauman Kalai and Raghuvansh R. Saxena (*"Polynomial Size,
Short-Circuit Resilient Circuits for `NC`"*, *16th Innovations in Theoretical Computer Science
Conference (ITCS 2025)*, LIPIcs Vol. 325, Art. 90, pp. 90:1–90:18,
`https://doi.org/10.4230/LIPIcs.ITCS.2025.90`; *ECCC* `TR25-013`,
`https://eccc.weizmann.ac.il/report/2025/013/`), bridging their polynomial-size `s^{O(c log c)}`
short-circuit resilient circuits (disproving the `[EHK+22]` quasi-polynomial blowup conjecture
for `NC`) directly to the repository's `B2Circuit`/`U_2` lower bounds and four meta-mathematical
complexity barriers:

1. **Complete KS '25 Short-Circuit Resilient Circuit & DAG-Protocol Suite
   (`ks25_complete_short_circuit_resilient_suite`, Peano-Free):**
   Unites `Theorem 3.4` (Parts 1 & 2 circuit ↔ DAG-protocol equivalence), `Appendix A`
   (`Theorem A.6` empty-edge trimming under `Ξ_Θ`), `Theorem 3.5` (`Ξ_Θ` protocol → `E_Θ` circuit),
   pre-`Theorem 3.5` out-degree-2 binarization (`binarizeOutDeg3_spec`), **`Theorem 3.7`**
   (polynomial-size `ksPolySizeBound (c₀ + 2) s` `s^{O(c log c)}` `Ξ_Θ`-resilient DAG protocols of
   depth `≤ 150 * (c₀ + 2) * Θ`), and **`Theorem 3.6`** (fan-in-`≤ 2` `E_Θ`-resilient De Morgan
   circuits of size `≤ 2 * ksPolySizeBound (c₀ + 2) s` and depth `≤ 300 * (c₀ + 2) * Θ`, plus
   compiled unate `B2Circuit` with Kleitman–Leighton–Ma `IsKLMThetaFault` resilience and the
   `n ≤ C₀.size` / native `B2Circuit` corollaries).
2. **Published Proof Repairs & Kernel-Verified Concrete Witnesses
   (`ks25_published_proof_repairs_and_concrete_witnesses`, Peano-Free):**
   Certifies all repaired proof steps and finite witnesses:
   - `[KS25-THM36-LOGS]`: `ks36CounterCircuit : KSCircuit 1024 (Fin 8)` (`n = 1024, s = 8, d = 5`,
     `Nat.log 2 1024 = 10`, `Nat.log 2 8 = 3`, `5 < 10^1`, `¬(5 < 3^1)`);
   - `[KS25-BASEB-NORM]`: explicit even base `ksBase s` (`4 ≤ B`, `B % 2 = 0`,
     `Nat.log 2 s < B ≤ Nat.log 2 s + 4`) and `normalizeDagProtocol_spec`;
   - `[KS25-EQ13-THETA]`: exact integer floor `ksTheta B c` (`1 ≤ Θ`, `4 c c^c Θ < ∇ (c - 1)^c`,
     `5 ∇ ≤ 150 c Θ`) with `decide` witnesses at `(B = 4, c = 2)` (`C(3)=14, C(4)=30, ∇=56, Θ=1,
     5∇=280`) and `(B = 4, c = 3)` (`C(15)=2613, C(16)=4800, ∇=10452, Θ=206`);
   - `[KS25-LEM48]`: repaired `Lemma 4.8` (`rew_B(v') = rew_B(u') + 1_{u' ∈ V'_B}` and `i'' = c`);
   - Post-`Theorem 3.5` naive gate-binarization counterexample
     (`ks25_naive_post_thm35_binarization_counterexample`).
3. **Peano-Free Live `B2Circuit`/`U_2` Lower-Bound & Four-Barrier Bridge
   (`ks25_peano_free_b2circuit_and_four_barriers_bridge`, Zero Peano Assumption):**
   Connects KS '25 directly to `NearMaxCircuitAndLinearBounds` (`u2_parity_three_n_bound`
   `≥ 3n - 3` over `U_2`, `b2_gate_elim_two_n_bound` `≥ 2n - 3` over `B_2` sharing the exact
   `B2Circuit` / `IsU2` / `ComputesB2Slice` types), Baker–Gill–Solovay relativization and
   Aaronson–Wigderson algebrization (`AlgebrizationBarrier`), Razborov–Rudich natural proofs
   (`NaturalProofsBarrier`), choice-free constructive separations
   (`GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`), and unconditional
   `V⁰` witnessed circuit lower-bound unprovability (`PichVTC0AndVNC1Unprovability`).
4. **Isolated Arithmetic-Consistency Capstone
   (`ks25_short_circuit_resilient_and_barrier_capstone`):**
   Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` exclusively to the final
   capstone theorem uniting KS '25 with `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`.
-/

set_option autoImplicit false

namespace PNP.KS25ShortCircuitResilientAtlas

open Classical
open PNP.NearMaxCircuitAndLinearBounds
open PNP.KS25CircuitDagBridgeCore
open PNP.KS25DagTrimmingCore
open PNP.KS25DagTrimmingAndB2BinarizationCore
open PNP.KS25ConfidencePotentialCore
open PNP.KS25ConfidenceAndSimulationCore
open PNP.KS25TraceAndIntervalCore
open PNP.KS25BackIntervalAnalysisCore
open PNP.KS25ResilientDagProtocolTheorem
open PNP.SecondOrderBoundedArith
open PNP.VTC0AndVNC1KPTWitnessing
open PNP.ParisWilkieAC0FregeIndependence
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.GrandBarrierSynthesis hiding Word

/-! ## Section 1: Complete KS '25 Short-Circuit Resilient Suite (Peano-Free) -/

/-- **Complete KS '25 Short-Circuit Resilient Circuits & DAG-Protocol Suite (Peano-Free):**
Unites `Theorem 3.4` (Parts 1 & 2), `Appendix A` (`Theorem A.6`), `Theorem 3.5`,
`binarizeOutDeg3_spec`, **`Theorem 3.7`** (explicit `s^{O(c log c)}` `Ξ_Θ`-resilient DAG
protocols), and **`Theorem 3.6`** (`E_Θ`-resilient fan-in-`≤ 2` De Morgan circuits, unate
`B2Circuit` KLM resilience, `n ≤ C₀.size` corollary, and native `B2Circuit` compilation) without
any arithmetic-consistency assumption. -/
theorem ks25_complete_short_circuit_resilient_suite :
    -- (1) Theorem 3.4 (Parts 1 & 2): De Morgan circuit <-> DAG protocol equivalence:
    ((∀ {n : Nat} {V : Type} [Fintype V] [DecidableEq V] (C : KSCircuit n V) {f : KSInput n → Bool},
        C.Computes f →
        let P := circuitToDag C f
        P.size = C.size ∧ P.depth = C.depth ∧ P.maxOutDeg = C.maxFanIn ∧
          P.RectangularCorrect (KWGame f)) ∧
      (∀ {n : Nat} {V : Type} [Fintype V] [DecidableEq V] {f : KSInput n → Bool},
        0 < n →
        ∀ (P : DagProtocol (KWInputOne f) (KWInputZero f) (Fin n) V),
        P.RectangularCorrect (KWGame f) →
        ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (C : KSCircuit n W),
          C.size ≤ max P.size 3 ∧ C.depth ≤ max P.depth 2 ∧
          C.maxFanIn ≤ max P.maxOutDeg 2 ∧ C.Computes f)) ∧
    -- (2) Appendix A (Theorem A.6), Theorem 3.5, & Pre-Theorem-3.5 Out-Degree-2 Binarization:
    ((∀ {X Y O V : Type} [Fintype V] [DecidableEq V] (P : DagProtocol X Y O V)
        {S : SearchProblem X Y O} {Θ : Nat},
        P.RectangularCorrectDespiteTheta S Θ →
        ∀ (e : V × V) (he : P.IsEmptyEdge Θ e),
          (P.removeEmptyEdge e he).RectangularCorrectDespiteTheta S Θ) ∧
      (∀ {n : Nat} {V : Type} [Fintype V] [DecidableEq V] {f : KSInput n → Bool} {Θ : Nat},
        0 < n →
        ∀ (P : DagProtocol (KWInputOne f) (KWInputZero f) (Fin n) V),
        P.RectangularCorrectDespiteTheta (KWGame f) Θ →
        ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (C : KSCircuit n W),
          C.size ≤ max P.size ((Θ + 1) ^ 2 + 2) ∧ C.depth ≤ max P.depth (2 * Θ + 2) ∧
          C.maxFanIn ≤ max P.maxOutDeg 2 ∧ C.ComputesDespiteETheta f Θ) ∧
      (∀ {X Y O V : Type} [Fintype V] [DecidableEq V] (P : DagProtocol X Y O V)
        {S : SearchProblem X Y O} {Θ : Nat},
        P.maxOutDeg ≤ 3 → P.RectangularCorrectDespiteTheta S Θ →
        let Pb := binarizeOutDeg3 P
        Pb.size ≤ 2 * P.size ∧ Pb.depth ≤ 2 * P.depth ∧ Pb.maxOutDeg ≤ 2 ∧
          Pb.RectangularCorrectDespiteTheta S Θ)) ∧
    -- (3) Theorem 3.7: Explicit s^{O(c log c)} Ξ_Θ-resilient DAG protocols:
    (∀ {X Y O V₀ : Type} [Fintype V₀] [DecidableEq V₀] (P₀ : DagProtocol X Y O V₀)
        {S : SearchProblem X Y O} {c₀ : Nat},
        2 ≤ c₀ → P₀.depth < (Nat.log 2 P₀.size) ^ (c₀ - 1) → P₀.RectangularCorrect S →
        let B := ksBase P₀.size
        let c := c₀ + 2
        let Θ := ksTheta B c
        1 ≤ Θ ∧
        ∃ (V' : Type) (_ : Fintype V') (_ : DecidableEq V') (P' : DagProtocol X Y O V'),
          P'.RectangularCorrectDespiteTheta S Θ ∧
          P'.depth ≤ 150 * c * Θ ∧
          P'.maxOutDeg ≤ max 1 P₀.maxOutDeg + 1 ∧
          P'.size ≤ ksPolySizeBound c P₀.size ∧
          (Θ + 1) ^ 2 + 2 ≤ P'.size) ∧
    -- (4) Theorem 3.6: E_Θ-resilient NC circuits + KLM-resilient U_2 B2Circuit + corollaries:
    ((∀ {n : Nat} {V₀ : Type} [Fintype V₀] [DecidableEq V₀] {f : KSInput n → Bool} {c₀ : Nat},
        0 < n → ∀ (C₀ : KSCircuit n V₀),
        C₀.Computes f → C₀.maxFanIn ≤ 2 → 2 ≤ c₀ →
        C₀.depth < (Nat.log 2 C₀.size) ^ (c₀ - 1) →
        let Θ := ksTheta (ksBase C₀.size) (c₀ + 2)
        1 ≤ Θ ∧
        ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (C : KSCircuit n W),
          C.ComputesDespiteETheta f Θ ∧
          C.depth ≤ 300 * (c₀ + 2) * Θ ∧
          C.size ≤ 2 * ksPolySizeBound (c₀ + 2) C₀.size ∧
          C.maxFanIn ≤ 2 ∧
          let B := ksCircuitFanIn2ToB2Circuit C
          B.size ≤ C.size ∧ B.IsU2 ∧
          ComputesB2Slice B (fun z => f (wordToKSInput n z)) n ∧
          (∀ fault : W → Option B2Op, IsKLMThetaFault C Θ fault →
            (ksB2CircuitWithFault C fault).WellFormed ∧
            ∀ z : NearMaxCircuitAndLinearBounds.Word, z.length = n →
              (ksB2CircuitWithFault C fault).eval z = f (wordToKSInput n z))) ∧
      (∀ {n : Nat} {V₀ : Type} [Fintype V₀] [DecidableEq V₀] {f : KSInput n → Bool} {c₀ : Nat},
        0 < n → ∀ (C₀ : KSCircuit n V₀),
        C₀.Computes f → C₀.maxFanIn ≤ 2 → n ≤ C₀.size → 2 ≤ c₀ →
        C₀.depth < (Nat.log 2 n) ^ (c₀ - 1) →
        let Θ := ksTheta (ksBase C₀.size) (c₀ + 2)
        1 ≤ Θ ∧
        ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (C : KSCircuit n W),
          C.ComputesDespiteETheta f Θ ∧
          C.depth ≤ 300 * (c₀ + 2) * Θ ∧
          C.size ≤ 2 * ksPolySizeBound (c₀ + 2) C₀.size ∧
          C.maxFanIn ≤ 2 ∧
          let B := ksCircuitFanIn2ToB2Circuit C
          B.size ≤ C.size ∧ B.IsU2 ∧
          ComputesB2Slice B (fun z => f (wordToKSInput n z)) n ∧
          (∀ fault : W → Option B2Op, IsKLMThetaFault C Θ fault →
            (ksB2CircuitWithFault C fault).WellFormed ∧
            ∀ z : NearMaxCircuitAndLinearBounds.Word, z.length = n →
              (ksB2CircuitWithFault C fault).eval z = f (wordToKSInput n z))) ∧
      (∀ (C₀ : B2Circuit) (hn : 0 < C₀.varCount) (hwf : C₀.WellFormed) {c₀ : Nat},
        C₀.IsU2 → 2 ≤ c₀ →
        (b2CircuitU2ToKSCircuit C₀ hn hwf).depth <
          (Nat.log 2 (2 * C₀.varCount + 2 * C₀.size + 1)) ^ (c₀ - 1) →
        let s := 2 * C₀.varCount + 2 * C₀.size + 1
        let Θ := ksTheta (ksBase s) (c₀ + 2)
        1 ≤ Θ ∧
        ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (C : KSCircuit C₀.varCount W),
          C.ComputesDespiteETheta (fun x => C₀.eval (ksInputToWord C₀.varCount x)) Θ ∧
          C.depth ≤ 300 * (c₀ + 2) * Θ ∧
          C.size ≤ 2 * ksPolySizeBound (c₀ + 2) s ∧
          C.maxFanIn ≤ 2 ∧
          let B := ksCircuitFanIn2ToB2Circuit C
          B.size ≤ C.size ∧ B.IsU2 ∧ ComputesB2Slice B C₀.eval C₀.varCount ∧
          (∀ fault : W → Option B2Op, IsKLMThetaFault C Θ fault →
            (ksB2CircuitWithFault C fault).WellFormed ∧
            ∀ z : NearMaxCircuitAndLinearBounds.Word, z.length = C₀.varCount →
              (ksB2CircuitWithFault C fault).eval z = C₀.eval z))) :=
  ⟨⟨fun C _ hcomp => ks25_theorem_3_4_part1 C hcomp,
    fun hn P hrc => ks25_theorem_3_4_part2 hn P hrc⟩,
   ⟨fun P _ _ hrc e he => ks25_theorem_a_6 P hrc e he,
    fun hn P hrc => ks25_theorem_3_5 hn P hrc,
    fun P _ _ hdeg hrc => binarizeOutDeg3_spec P hdeg hrc⟩,
   fun P₀ _ _ hc₀ hdepth hrc => ks25_theorem_3_7 P₀ hc₀ hdepth hrc,
   ⟨fun hn C₀ hcomp hfan hc₀ hdepth => ks25_theorem_3_6 hn C₀ hcomp hfan hc₀ hdepth,
    fun hn C₀ hcomp hfan hns hc₀ hdepth =>
      ks25_theorem_3_6_all_inputs_referenced hn C₀ hcomp hfan hns hc₀ hdepth,
    fun C₀ hn hwf _ hu2 hc₀ hdepth => ks25_theorem_3_6_b2circuit_klm C₀ hn hwf hu2 hc₀ hdepth⟩⟩

/-! ## Section 2: Published Proof Repairs & Concrete Witnesses (Peano-Free) -/

/-- **Kernel-Verified Published Proof Repairs & Finite Witnesses (Peano-Free):**
Certifies every repaired detail and concrete finite witness:
1. **`[KS25-THM36-LOGS]`:** `ks25_thm36_log_witness` (`n = 1024, s = 8, d = 5`) and the concrete
   circuit witness `ks36CounterCircuit : KSCircuit 1024 (Fin 8)`;
2. **`[KS25-BASEB-NORM]`:** `ksBase_spec` (`4 ≤ B`, even, `Nat.log 2 s < B ≤ Nat.log 2 s + 4`)
   and `normalizeDagProtocol_spec`;
3. **`[KS25-EQ13-THETA]`:** `ks25_eq13_theta_spec` plus concrete `decide` evaluations at
   `B = 4, c = 2` (`C(3)=14, C(4)=30, ∇=56, Θ=1, 5∇=280`) and `B = 4, c = 3` (`C(15)=2613,
   C(16)=4800, ∇=10452, Θ=206`);
4. **`[KS25-LEM48]`:** repaired `ks25_lemma_4_8` (`rew_B(v') = rew_B(u') + 1_{u' ∈ V'_B}`);
5. **Post-`Theorem 3.5` Binarization Counterexample:**
   `ks25_naive_post_thm35_binarization_counterexample`. -/
theorem ks25_published_proof_repairs_and_concrete_witnesses :
    -- (1) [KS25-THM36-LOGS]: n=1024, s=8, d=5 counterexample circuit & decide arithmetic:
    ((Nat.log 2 1024 = 10 ∧ Nat.log 2 8 = 3 ∧
        5 < (Nat.log 2 1024) ^ (2 - 1) ∧ ¬(5 < (Nat.log 2 8) ^ (2 - 1))) ∧
      (ks36CounterCircuit.size = 8 ∧ ks36CounterCircuit.depth = 5 ∧
        ks36CounterCircuit.maxFanIn ≤ 2 ∧
        ks36CounterCircuit.Computes (fun x : KSInput 1024 => x ⟨0, by decide⟩) ∧
        ks36CounterCircuit.depth < (Nat.log 2 1024) ^ (2 - 1) ∧
        ¬(ks36CounterCircuit.depth < (Nat.log 2 ks36CounterCircuit.size) ^ (2 - 1)))) ∧
    -- (2) [KS25-BASEB-NORM]: Explicit even base B and normalization bounds:
    ((∀ s : Nat, 4 ≤ ksBase s ∧ ksBase s % 2 = 0 ∧
        Nat.log 2 s < ksBase s ∧ ksBase s ≤ Nat.log 2 s + 4) ∧
      (∀ {X Y O V₀ : Type} [Fintype V₀] [DecidableEq V₀] (P₀ : DagProtocol X Y O V₀)
        {c₀ : Nat} (hc₀ : 2 ≤ c₀) (hdepth : P₀.depth < (Nat.log 2 P₀.size) ^ (c₀ - 1)),
        (normalizeDagProtocol P₀ hc₀ hdepth).proto.size ≤
          (P₀.size ^ 2 + P₀.size + 1) * ksBase P₀.size ^ (c₀ + 1) ∧
        (normalizeDagProtocol P₀ hc₀ hdepth).proto.maxOutDeg ≤ max 1 P₀.maxOutDeg ∧
        (∀ {S : SearchProblem X Y O},
          P₀.RectangularCorrect S → (normalizeDagProtocol P₀ hc₀ hdepth).proto.RectangularCorrect S))) ∧
    -- (3) [KS25-EQ13-THETA]: Exact integer floor Θ + tight (B=4, c=2) and (B=4, c=3) witnesses:
    ((∀ {B c : Nat}, 4 ≤ B → 2 ≤ c →
        1 ≤ ksTheta B c ∧
        4 * c * c ^ c * ksTheta B c < ksNabla B c * (c - 1) ^ c ∧
        5 * ksNabla B c ≤ 150 * c * ksTheta B c ∧
        ksNabla B c ≤ 16 * c ^ (1 + (c - 1) * (B - 1)) ∧
        confC B c (B ^ (c - 1)) < ksNabla B c) ∧
      (confC 4 2 3 = 14 ∧ confC 4 2 4 = 30 ∧ ksNabla 4 2 = 56 ∧ ksTheta 4 2 = 1 ∧
        5 * ksNabla 4 2 = 280) ∧
      (confC 4 3 15 = 2613 ∧ confC 4 3 16 = 4800 ∧ ksNabla 4 3 = 10452 ∧ ksTheta 4 3 = 206)) ∧
    -- (4) [KS25-LEM48]: Repaired Lemma 4.8 rewind accounting:
    (∀ {X Y O V : Type} [Fintype V] [DecidableEq V] {B c : Nat}
      (N : NormalizedDagProtocol X Y O V B c) {u' v' : SimVertex V c (ksNabla B c)},
      (simProtocol N).Reaches (simProtocol N).rt u' →
      (u', v') ∈ (simProtocol N).edges →
      v' = simRewindTarget N u' →
      v'.rewA.val = u'.rewA.val + (if simKind N u' = .alice then 1 else 0) ∧
      v'.rewB.val = u'.rewB.val + (if simKind N u' = .bob then 1 else 0) ∧
      v'.cnf.val + 1 = u'.cnf.val +
        (if N.d u'.v < 2 ∧ u'.cnf.val = confC B c (N.d u'.v) then 1 else 0) ∧
      (v'.nxt = u'.nxt ∨ v'.nxt = N.proto.rt) ∧
      simSet v' ⊆ simSet u') ∧
    -- (5) Post-Theorem-3.5 naive gate-binarization counterexample:
    (postBinCounterCircuit.maxFanIn ≤ 2 ∧
      (∀ x : KSInput 1, postBinCounterCircuit.eval x = preBinCounterCircuit.eval x) ∧
      preBinCounterCircuit.ComputesDespiteETheta (fun _ => false) 1 ∧
      ¬postBinCounterCircuit.ComputesDespiteETheta (fun _ => false) 1) :=
  ⟨⟨ks25_thm36_log_witness, ks25_thm36_unused_vars_counterexample⟩,
   ⟨ksBase_spec, fun P₀ _ hc₀ hdepth => normalizeDagProtocol_spec P₀ hc₀ hdepth⟩,
   ⟨fun hb hc => ks25_eq13_theta_spec hb hc, ks25_eq13_witness_b4_c2, ks25_eq13_witness_b4_c3⟩,
   fun N _ _ hreach hed hrew => ks25_lemma_4_8 N hreach hed hrew,
   ks25_naive_post_thm35_binarization_counterexample⟩

/-! ## Section 3: Peano-Free Live `B2Circuit`/`U_2` Lower-Bound & Four-Barrier Bridge -/

/-- **Peano-Free `B2Circuit`/`U_2` Lower-Bound & Four-Barrier Bridge (Zero Peano Assumption):**
Bridges KS '25 directly to:
1. Unconditional choice-free `U_2` (`≥ 3n - 3` for `parity`) and `B_2` (`≥ 2n - 3` for `mod3Eq`)
   circuit lower bounds in `NearMaxCircuitAndLinearBounds` sharing the exact `B2Circuit` / `IsU2` /
   `ComputesB2Slice` model compiled by `ks25_theorem_3_6_b2circuit_klm`;
2. Baker–Gill–Solovay relativization and Aaronson–Wigderson algebrization (`AlgebrizationBarrier`);
3. Razborov–Rudich natural proofs (`NaturalProofsBarrier`) & choice-free constructive separations
   (`GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`);
4. Unconditional `V⁰` witnessed circuit lower-bound unprovability (`PichVTC0AndVNC1Unprovability`). -/
theorem ks25_peano_free_b2circuit_and_four_barriers_bridge :
    -- (1) Native B2Circuit / U_2 unconditional linear lower bounds (shared B2Circuit type):
    ((∀ (n : Nat) (C : B2Circuit),
        C.WellFormed → C.IsU2 → ComputesB2Slice C parity n → C.size ≥ 3 * n - 3) ∧
      (∀ (n : Nat) (C : B2Circuit),
        C.WellFormed → ComputesB2Slice C mod3Eq n → C.size ≥ 2 * n - 3)) ∧
    -- (2) Relativization & Algebrization barriers (AlgebrizationBarrier, Peano-free):
    (((∀ L : List Bool → Bool,
          PNP.OracleComplexityClasses.InNPA PNP.CircuitClosureOracle.bstar L →
            PNP.OracleComplexityClasses.InPA PNP.CircuitClosureOracle.bstar L) ∧
        (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
            (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
          ¬ PNP.OracleComplexityClasses.InPA PNP.AlgebrizationBarrier.sepOracle
              (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle))) ∧
      ((∀ L : List Bool → Bool,
          PNP.OracleComplexityClasses.InNPA
            (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L →
          PNP.OracleComplexityClasses.InPA
            (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L) ∧
        (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
            (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
          ¬ PNP.OracleComplexityClasses.InPA
              (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
              (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle)))) ∧
    -- (3) Razborov–Rudich natural proofs barrier & choice-free constructive separations:
    ((∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    -- (4) Unconditional V⁰ witnessed circuit lower-bound unprovability (Pich / Krajíček):
    (∀ (lenTerm : NumTerm) (fBit : SigmaB0Form),
      (∀ n : Nat,
        let N := n + (5 * n + 1) + 2 + circuitEncLen n (5 * n + 1)
        n + (5 * n + 1) ≤ lenTerm.evalLen (fun _ => 0) (singleLen N)) →
      IsEmpty (V0CalcProof [] []
        [.bExStr 1 lenTerm
          (PNP.PichVTC0AndVNC1Unprovability.witnessedCircuitLBMatrix fBit)])) :=
  let h3 := PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis
  ⟨⟨fun n C hwf hu hc => u2_parity_three_n_bound n C hwf hu hc,
    fun n C hwf hc => b2_gate_elim_two_n_bound n C hwf hc⟩,
   ⟨⟨h3.1.1, h3.1.2.1⟩,
    ⟨h3.2.2.2.2.1, h3.2.2.2.2.2⟩⟩,
   ⟨PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
    unconditional_constructive_separations_choice_free.1,
    unconditional_constructive_separations_choice_free.2.1⟩,
   PNP.PichVTC0AndVNC1Unprovability.v0_cannot_prove_witnessed_lb_unconditional⟩

/-! ## Section 4: Isolated Arithmetic-Consistency Capstone -/

/-- **KS '25 Short-Circuit Resilient `NC` Circuits & Four-Barrier Complexity Capstone
(Isolated `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`):**
Isolates the Peano arithmetic consistency assumption exclusively to this final capstone theorem,
uniting:
1. Headline KS '25 `Theorem 3.7`, repaired `Theorem 3.6` (with KLM-resilient `B2Circuit`), and
   concrete finite witnesses (`B = 4, c = 2` and `n = 1024, s = 8, d = 5`);
2. The repository's four-barrier & escape-route synthesis
   (`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`). -/
theorem ks25_short_circuit_resilient_and_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Headline KS '25 Theorem 3.7, Theorem 3.6, & finite repair witnesses:
    ((∀ {X Y O V₀ : Type} [Fintype V₀] [DecidableEq V₀] (P₀ : DagProtocol X Y O V₀)
        {S : SearchProblem X Y O} {c₀ : Nat},
        2 ≤ c₀ → P₀.depth < (Nat.log 2 P₀.size) ^ (c₀ - 1) → P₀.RectangularCorrect S →
        let B := ksBase P₀.size
        let c := c₀ + 2
        let Θ := ksTheta B c
        1 ≤ Θ ∧
        ∃ (V' : Type) (_ : Fintype V') (_ : DecidableEq V') (P' : DagProtocol X Y O V'),
          P'.RectangularCorrectDespiteTheta S Θ ∧
          P'.depth ≤ 150 * c * Θ ∧
          P'.maxOutDeg ≤ max 1 P₀.maxOutDeg + 1 ∧
          P'.size ≤ ksPolySizeBound c P₀.size ∧
          (Θ + 1) ^ 2 + 2 ≤ P'.size) ∧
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
          C.maxFanIn ≤ 2 ∧
          let B := ksCircuitFanIn2ToB2Circuit C
          B.size ≤ C.size ∧ B.IsU2 ∧
          ComputesB2Slice B (fun z => f (wordToKSInput n z)) n ∧
          (∀ fault : W → Option B2Op, IsKLMThetaFault C Θ fault →
            (ksB2CircuitWithFault C fault).WellFormed ∧
            ∀ z : NearMaxCircuitAndLinearBounds.Word, z.length = n →
              (ksB2CircuitWithFault C fault).eval z = f (wordToKSInput n z))) ∧
      ((confC 4 2 3 = 14 ∧ confC 4 2 4 = 30 ∧ ksNabla 4 2 = 56 ∧ ksTheta 4 2 = 1 ∧
          5 * ksNabla 4 2 = 280) ∧
        (Nat.log 2 1024 = 10 ∧ Nat.log 2 8 = 3 ∧
          5 < (Nat.log 2 1024) ^ (2 - 1) ∧ ¬(5 < (Nat.log 2 8) ^ (2 - 1))))) ∧
    -- (2) Four-barrier & escape-route synthesis (isolated Peano consistency):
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
  let hb := four_barrier_and_escape_route_synthesis
  ⟨⟨fun P₀ _ _ hc₀ hdepth hrc => ks25_theorem_3_7 P₀ hc₀ hdepth hrc,
    fun hn C₀ hcomp hfan hc₀ hdepth => ks25_theorem_3_6 hn C₀ hcomp hfan hc₀ hdepth,
    ⟨ks25_eq13_witness_b4_c2, ks25_thm36_log_witness⟩⟩,
   ⟨hb.1.1.2.2.2.2.2.2,
    hb.1.2,
    hb.2.1.2,
    hb.2.2.1.1,
    hb.2.2.2.1⟩⟩


end PNP.KS25ShortCircuitResilientAtlas
