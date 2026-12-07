/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FS04ProbabilisticAdviceMachineCore
import PNP.FS04DelayedDiagonalizationCore
import PNP.FS04BPTIMEHierarchyTheorem
import PNP.ClockedDiagonal
import PNP.WilliamsBinaryInstantiationHierarchy
import PNP.EasyWitnessWilliamsBridge
import PNP.SanthanamMA1LowerBound
import PNP.KannanTheorem

/-!
# Fortnow–Santhanam Probabilistic Time Hierarchy Atlas (FOCS 2004)

This atlas module unifies our formalization of Lance Fortnow and Rahul Santhanam,
*"Hierarchy Theorems for Probabilistic Polynomial Time"* (*FOCS 2004*, pp. 319–324,
`doi:10.1109/focs.2004.33`) with the surrounding time-hierarchy, delayed-diagonalization,
non-uniform advice, and circuit lower-bound theorems in this repository.

## Architectural Pillars

1. **Pillar 1 — Probabilistic Machine Core, Amplification, and Zero-Bit Obstruction
   (`fs04_pillar1_probabilistic_machine_core`):**
   - Exact rational Chernoff–Hoeffding majority amplification (`12 * s + 1` repetitions
     drive two-sided error below `(1 / 2)^s` while preserving the advice function).
   - Universal clocked simulator probability preservation (`univProbSim_accProb`).
   - Semantic-class diagonalization obstructions explaining why direct complementation
     cannot establish a `0`-bit `BPTIME` hierarchy
     (`direct_complement_preserves_promise_violation`,
     `no_direct_universal_diag_preserves_bpp_promise`,
     `promise_untestable_from_half_coins`, and the zero-hypothesis concrete witness
     `fs04_zero_bit_semantic_obstruction_concrete`).

2. **Pillar 2 — Fortnow–Santhanam Probabilistic Time Hierarchies
   (`fs04_pillar2_bptime_rtime_zptime_hierarchies`):**
   - Model-independent `1`-bit advice strict hierarchies for two-sided, one-sided, and
     zero-error probabilistic polynomial time:
     `BPTIME(n^c)/1 ⊊ BPTIME(n^{c+1})/1`, `RTIME(n^c)/1 ⊊ RTIME(n^{c+1})/1`, and
     `ZPTIME(n^c)/1 ⊊ ZPTIME(n^{c+1})/1`, plus polynomial-gap and sandwich corollaries.
   - Advice-free (`0`-bit) promise-problem strict hierarchy
     `PromiseBPTIME(n^c) ⊊ PromiseBPTIME(n^{c+1})` and advice-tradeoff separation
     `BPTIME(n^c)/a ⊊ BPTIME(n^{c+1})/(a + 1)` (yielding `BPTIME(n^c) ⊊ BPTIME(n^{c+1})/1`).
   - Zero-hypothesis concrete instantiations on `concreteProbModel`
     (`fs04_bptime_one_bit_hierarchy_concrete`,
     `fs04_promise_bptime_hierarchy_concrete`,
     `fs04_bptime_advice_tradeoff_concrete`).

3. **Pillar 3 — Deterministic, Nondeterministic, and Easy-Witness Hierarchy Bridges
   (`fs04_pillar3_deterministic_nondeterministic_time_bridges`):**
   - Direct clocked deterministic diagonalization (`PNP.ClockedDiagonal.defeats_candidate`,
     `PNP.ClockedDiagonal.tableMachine_correct_and_time`), contrasting syntactic machines
     where direct complementation succeeds immediately with semantic probabilistic classes.
   - Physical `BinaryMachine` nondeterministic delayed diagonalization
     (`PNP.WilliamsBinaryInstantiation.bm_ntime_hierarchy`, `bm_ntime_witness_hierarchy`).
   - Williams's `NEXP` easy-witness and faster-than-brute-force SAT hierarchy bridge
     (`PNP.EasyWitnessWilliamsBridge.williams_nexp_ntime_hierarchy_bridge`,
     `williams_faster_sat_implies_circuit_lower_bound`).

4. **Pillar 4 — Non-Uniform One-Bit Advice and Circuit Lower-Bound Bridges
   (`fs04_pillar4_nonuniform_advice_circuit_bridges`):**
   - Santhanam's `MA/1 ⊄ SIZE(n^k)` circuit lower bound
     (`PNP.SanthanamMA1LowerBound.santhanam_ma_advice1_circuit_lower_bound`), which uses
     a single bit of advice for the same semantic-promise reason as Fortnow–Santhanam (2004).
   - Santhanam's `MA/0` regime-spoofing obstruction
     (`ma_zero_advice_regime_spoofing_obstruction`), exact advice-elimination equivalence
     (`advice_elimination_iff_regime_decidable`), and conditional PRG lift to `NP/1`
     (`prg_lifts_santhanam_to_np_advice1_lower_bound`).
   - Constructive choice-free Kannan's theorem `Σ₂^P ⊄ SIZE(n^k)`
     (`PNP.KannanTheorem.kannan_sigma2_circuit_lower_bound`,
     `constructive_single_kannan_theorem`).

## Honest Scope Notes

- **Zero-bit `BPTIME` hierarchy:** Whether `BPTIME(n^c) ⊊ BPTIME(n^{c+1})` holds with
  zero bits of advice remains an open problem in computational complexity theory; this
  atlas formalizes the `1`-bit advice, promise-problem, and `(a → a + 1)` advice-step
  hierarchies proved by Fortnow and Santhanam (FOCS 2004), together with the formal
  semantic obstructions explaining why direct complementation fails at `0` bits.
- **Concrete model vs. physical 1-tape compilation:** `concreteProbModel` is a countable,
  total, fuel-stepped probabilistic program model with exact coin-prefix causality and zero
  unproved hypotheses; compiling probabilistic advice transducers onto a physical single-tape
  Turing machine with explicit overhead polynomials is a separate engineering layer.
-/

namespace PNP.ProbabilisticHierarchyFS04Atlas

open PNP.FS04ProbabilisticAdviceMachineCore
open PNP.FS04DelayedDiagonalizationCore
open PNP.FS04BPTIMEHierarchyTheorem

/-! ## Pillar 1: Probabilistic Machine Core, Amplification, and Zero-Bit Obstruction -/

/-- **Pillar 1 (`fs04_pillar1_probabilistic_machine_core`):**
Bundles the core probabilistic machine theorems from `FS04ProbabilisticAdviceMachineCore`
and the concrete zero-bit semantic obstruction from `FS04BPTIMEHierarchyTheorem`:
1. Pure-rational MGF Chernoff–Hoeffding majority amplification (`majorityAmplify M (6 * s)`,
   i.e., `12 * s + 1` repetitions, reduces error to `≤ (1 / 2)^s` while preserving advice).
2. Universal clocked simulator probability preservation (`univProbSim_accProb`).
3. Direct complementation preserves promise violations (`1/2 ↦ 1/2`), preventing any direct
   universal diagonalizer from preserving the `BPTIME` promise across all inputs.
4. `constMachine true T` and `fairCoinMachine T` agree on exactly half (`2^(T-1)`) of all
   coin strings, yet the former satisfies `HasBPPPromiseAt` and the latter violates it
   (`promise_untestable_from_half_coins`).
5. Concrete zero-hypothesis instantiation of the `0`-bit semantic obstruction on
   `concreteProbModel`. -/
theorem fs04_pillar1_probabilistic_machine_core :
    (∀ (M : ProbAdviceMachine) (L : BitWord → Bool) (α : Nat → BitWord) (s : Nat),
      DecidesBPP M L α →
      DecidesWithError (majorityAmplify M (6 * s)) L α ((1 / 2 : ℚ) ^ s)) ∧
    (∀ (S : ClockedProbModel) (e : Nat) (T₁ T₂ : Nat → Nat),
      (∀ n, T₁ n ≤ T₂ n) →
      ∀ x α,
        accProb ⟨fun z β r => S.univProbSim e z β r (T₁ z.length), T₂⟩ x α =
        accProb (S.toMachine (S.decode e) T₁) x α) ∧
    (∀ (M : ProbAdviceMachine) (x α : BitWord),
      ¬ HasBPPPromiseAt M x α → ¬ HasBPPPromiseAt (complementMachine M) x α) ∧
    (∀ (S : ClockedProbModel) (T : Nat → Nat) (m_half : S.Code),
      (∀ x α r, 1 ≤ T x.length → S.eval m_half x α r (T x.length) = r.headD false) →
      ∀ (D : ProbAdviceMachine) (α : Nat → BitWord) (witness : Nat → BitWord),
        (∀ i, 1 ≤ T (witness i).length) →
        (∀ i : Nat,
          accProb D (witness i) (α (witness i).length) =
          1 - accProb (S.toMachine (S.decode i) T) (witness i) (α (witness i).length)) →
        ¬ (∀ x : BitWord, HasBPPPromiseAt D x (α x.length))) ∧
    (∀ (T : Nat → Nat) (x α : BitWord),
      1 ≤ T x.length →
      HasBPPPromiseAt (constMachine true T) x α ∧
      ¬ HasBPPPromiseAt (fairCoinMachine T) x α ∧
      (Finset.univ.filter fun r : Fin (2 ^ T x.length) =>
        (constMachine true T).run x α (bitsOfFin (T x.length) r) =
        (fairCoinMachine T).run x α (bitsOfFin (T x.length) r)).card * 2 =
        2 ^ T x.length) ∧
    (∀ (T : Nat → Nat) (D : ProbAdviceMachine) (α : Nat → BitWord) (witness : Nat → BitWord),
      (∀ i, 1 ≤ T (witness i).length) →
      (∀ i : Nat,
        accProb D (witness i) (α (witness i).length) =
        1 - accProb (concreteProbModel.toMachine (concreteProbModel.decode i) T)
          (witness i) (α (witness i).length)) →
      ¬ (∀ x : BitWord, HasBPPPromiseAt D x (α x.length))) :=
  ⟨fun M L α s hdec => majorityAmplify_exp_error M L α s hdec,
   fun S e T₁ T₂ hle x α => univProbSim_accProb S e T₁ T₂ hle x α,
   fun M x α h => direct_complement_preserves_promise_violation M x α h,
   fun S T m_half hhalf D α w hT hdiag =>
     no_direct_universal_diag_preserves_bpp_promise S T m_half hhalf D α w hT hdiag,
   fun T x α hT => promise_untestable_from_half_coins T x α hT,
   fun T D α w hT hdiag => fs04_zero_bit_semantic_obstruction_concrete T D α w hT hdiag⟩

/-! ## Pillar 2: Fortnow–Santhanam Probabilistic Time Hierarchies -/

/-- **Pillar 2 (`fs04_pillar2_bptime_rtime_zptime_hierarchies`):**
Bundles all model-independent and zero-hypothesis concrete Fortnow–Santhanam (FOCS 2004)
probabilistic time hierarchies proved across `FS04DelayedDiagonalizationCore` and
`FS04BPTIMEHierarchyTheorem`:
1. `BPTIME(n^c)/1 ⊊ BPTIME(n^{c+1})/1` for every `c ≥ 1` (`fs04_bptime_one_bit_hierarchy`).
2. `BPTIME(n^c)/1 ⊊ BPTIME(n^d)/1` for all `1 ≤ c < d` (`fs04_bptime_poly_gap_hierarchy`).
3. Advice-free `PromiseBPTIME(n^c) ⊊ PromiseBPTIME(n^{c+1})` (`fs04_promise_bptime_hierarchy`).
4. Advice-tradeoff `BPTIME(n^c)/a ⊊ BPTIME(n^{c+1})/(a + 1)` (`fs04_bptime_advice_tradeoff`).
5. One-sided error `RTIME(n^c)/1 ⊊ RTIME(n^{c+1})/1` (`fs04_rtime_one_bit_hierarchy`).
6. Zero-error `ZPTIME(n^c)/1 ⊊ ZPTIME(n^{c+1})/1` (`fs04_zptime_one_bit_hierarchy`).
7. Concrete zero-hypothesis instantiations on `concreteProbModel` for `BPTIME/1`,
   `PromiseBPTIME`, and `BPTIME/a → BPTIME/(a + 1)`. -/
theorem fs04_pillar2_bptime_rtime_zptime_hierarchies :
    (∀ {S : ClockedProbModel}, HasFS04Closure S → ∀ {c : Nat}, 1 ≤ c →
      (∀ L, InBPTIME1 S (fun n => n ^ c) L → InBPTIME1 S (fun n => n ^ (c + 1)) L) ∧
      (∃ L : BitWord → Bool,
        InBPTIME1 S (fun n => n ^ (c + 1)) L ∧ ¬ InBPTIME1 S (fun n => n ^ c) L)) ∧
    (∀ {S : ClockedProbModel}, HasFS04Closure S → ∀ {c d : Nat}, 1 ≤ c → c < d →
      (∀ L, InBPTIME1 S (fun n => n ^ c) L → InBPTIME1 S (fun n => n ^ d) L) ∧
      (∃ L : BitWord → Bool,
        InBPTIME1 S (fun n => n ^ d) L ∧ ¬ InBPTIME1 S (fun n => n ^ c) L)) ∧
    (∀ {S : ClockedProbModel}, HasFS04Closure S → ∀ {c : Nat}, 1 ≤ c →
      (∀ P, InPromiseBPTIME S (fun n => n ^ c) P → InPromiseBPTIME S (fun n => n ^ (c + 1)) P) ∧
      (∃ P : PromiseProblem,
        InPromiseBPTIME S (fun n => n ^ (c + 1)) P ∧ ¬ InPromiseBPTIME S (fun n => n ^ c) P)) ∧
    (∀ {S : ClockedProbModel}, HasFS04Closure S → ∀ {c a : Nat}, 1 ≤ c → a ≤ linStart c 0 →
      ∃ L : BitWord → Bool,
        InBPTIMEAdvice S (fun n => n ^ (c + 1)) (fun _ => a + 1) L ∧
        ¬ InBPTIMEAdvice S (fun n => n ^ c) (fun _ => a) L) ∧
    (∀ {S : ClockedProbModel}, HasFS04Closure S → ∀ {c : Nat}, 1 ≤ c →
      (∀ L, InRTIME1 S (fun n => n ^ c) L → InRTIME1 S (fun n => n ^ (c + 1)) L) ∧
      (∃ L : BitWord → Bool,
        InRTIME1 S (fun n => n ^ (c + 1)) L ∧ ¬ InRTIME1 S (fun n => n ^ c) L)) ∧
    (∀ {S : ClockedZPPModel}, HasFS04ZPPClosure S → ∀ {c : Nat}, 1 ≤ c →
      (∀ L, InZPTIME1 S (fun n => n ^ c) L → InZPTIME1 S (fun n => n ^ (c + 1)) L) ∧
      (∃ L : BitWord → Bool,
        InZPTIME1 S (fun n => n ^ (c + 1)) L ∧ ¬ InZPTIME1 S (fun n => n ^ c) L)) ∧
    (∀ {c : Nat}, 1 ≤ c →
      (∀ L, InBPTIME1 concreteProbModel (fun n => n ^ c) L →
        InBPTIME1 concreteProbModel (fun n => n ^ (c + 1)) L) ∧
      (∃ L : BitWord → Bool,
        InBPTIME1 concreteProbModel (fun n => n ^ (c + 1)) L ∧
        ¬ InBPTIME1 concreteProbModel (fun n => n ^ c) L)) ∧
    (∀ {c : Nat}, 1 ≤ c →
      ∃ P : PromiseProblem,
        InPromiseBPTIME concreteProbModel (fun n => n ^ (c + 1)) P ∧
        ¬ InPromiseBPTIME concreteProbModel (fun n => n ^ c) P) ∧
    (∀ {c a : Nat}, 1 ≤ c → a ≤ linStart c 0 →
      ∃ L : BitWord → Bool,
        InBPTIMEAdvice concreteProbModel (fun n => n ^ (c + 1)) (fun _ => a + 1) L ∧
        ¬ InBPTIMEAdvice concreteProbModel (fun n => n ^ c) (fun _ => a) L) :=
  ⟨fun {_} cl {_} hc => fs04_bptime_one_bit_hierarchy cl hc,
   fun {_} cl {_ _} hc hcd => fs04_bptime_poly_gap_hierarchy cl hc hcd,
   fun {_} cl {_} hc => fs04_promise_bptime_hierarchy cl hc,
   fun {_} cl {_ _} hc ha => fs04_bptime_advice_tradeoff cl hc ha,
   fun {_} cl {_} hc => fs04_rtime_one_bit_hierarchy cl hc,
   fun {_} cl {_} hc => fs04_zptime_one_bit_hierarchy cl hc,
   fun {_} hc => fs04_bptime_one_bit_hierarchy_concrete hc,
   fun {_} hc => fs04_promise_bptime_hierarchy_concrete hc,
   fun {_ _} hc ha => fs04_bptime_advice_tradeoff_concrete hc ha⟩

/-! ## Pillar 3: Deterministic, Nondeterministic, and Easy-Witness Hierarchy Bridges -/

/-- **Pillar 3 (`fs04_pillar3_deterministic_nondeterministic_time_bridges`):**
Connects Fortnow–Santhanam's probabilistic delayed diagonalization to the repository's
deterministic, nondeterministic, and Williams easy-witness time-hierarchy results:
1. Direct clocked deterministic diagonalization defeats every candidate `w < p`
   (`PNP.ClockedDiagonal.defeats_candidate`) and compiles to a linear-time `TM0` machine
   (`PNP.ClockedDiagonal.tableMachine_correct_and_time`).
2. Physical `BinaryMachine` nondeterministic delayed diagonalization separates
   `InBM_NTIME (2^n)` from `InBM_NTIME t` for every `t(n) ≤ 2^(n/3)` eventually
   (`PNP.WilliamsBinaryInstantiation.bm_ntime_hierarchy`), and separates witness-bounded
   `InBM_NTIME_Witness W T` (`bm_ntime_witness_hierarchy`).
3. Williams's `NEXP` lower-bound bridge derives a contradiction from universal easy
   witnesses, defect circuits, and faster-than-brute-force SAT via the nondeterministic
   time hierarchy (`PNP.EasyWitnessWilliamsBridge.williams_nexp_ntime_hierarchy_bridge`,
   `williams_faster_sat_implies_circuit_lower_bound`). -/
theorem fs04_pillar3_deterministic_nondeterministic_time_bridges :
    (∀ (run : PNP.ClockedDiagonal.Runs) (p w : Nat), w < p →
      ¬ PNP.ClockedDiagonal.CorrectWithinClock run (PNP.ClockedDiagonal.language run p) w) ∧
    (∀ (run : PNP.ClockedDiagonal.Runs) (p : Nat) (input : PNP.ClockedDiagonal.Word),
      PNP.ClockedSearch.HaltsIn (Turing.TM0.step (PNP.ClockedDiagonal.tableMachine run p))
        (PNP.FiniteTableMachine.reading (PNP.ClockedDiagonal.automaton run p).start [] input)
        (input.length + 1) ∧
      (PNP.ClockedSearch.run (Turing.TM0.step (PNP.ClockedDiagonal.tableMachine run p))
        (input.length + 1)
        (PNP.FiniteTableMachine.reading (PNP.ClockedDiagonal.automaton run p).start [] input)).1.q =
        .inr (PNP.ClockedDiagonal.language run p input)) ∧
    (∀ {t : Nat → Nat}, (∃ n₀, ∀ n ≥ n₀, t n ≤ 2 ^ (n / 3)) →
      ∃ L : PNP.BinaryMachine.Word → Bool,
        PNP.WilliamsBinaryInstantiation.InBM_NTIME (fun n => 2 ^ n) L ∧
        ¬ PNP.WilliamsBinaryInstantiation.InBM_NTIME t L) ∧
    (∀ {W T : Nat → Nat},
      (∃ n₀, ∀ n ≥ n₀, W n ≤ 2 ^ (n / 3)) →
      (∃ n₀, ∀ n ≥ n₀, T n * (n + 2) ^ 15 ≤ 2 ^ n) →
      ∃ L : PNP.BinaryMachine.Word → Bool,
        PNP.WilliamsBinaryInstantiation.InBM_NTIME (fun n => 2 ^ n) L ∧
        ¬ PNP.WilliamsBinaryInstantiation.InBM_NTIME_Witness W T L) ∧
    (PNP.EasyWitnessWilliamsBridge.WilliamsComplexitySystem →
      ∀ {S D_bound T_fast : Nat → Nat},
      (∀ V : PNP.EasyWitnessWilliamsBridge.SuccinctTableVerifier,
        PNP.EasyWitnessWilliamsBridge.HasEasyWitnesses V S) →
      (∀ V : PNP.EasyWitnessWilliamsBridge.SuccinctTableVerifier,
        PNP.EasyWitnessWilliamsBridge.DefectCircuitSpec V D_bound) →
      PNP.EasyWitnessWilliamsBridge.FasterThanBruteForceSAT D_bound T_fast →
      (∃ n₀ : Nat, ∀ n ≥ n₀,
        (S n + T_fast n + D_bound n + n + 1) * (n + 1) * (n + 1) < 2 ^ n) →
      False) ∧
    (∀ {B S D_bound T_fast : Nat → Nat},
      PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
      False) :=
  ⟨fun run p w hw => PNP.ClockedDiagonal.defeats_candidate run p w hw,
   fun run p input => PNP.ClockedDiagonal.tableMachine_correct_and_time run p input,
   fun {_} ht => PNP.WilliamsBinaryInstantiation.bm_ntime_hierarchy ht,
   fun {_ _} hW hT => PNP.WilliamsBinaryInstantiation.bm_ntime_witness_hierarchy hW hT,
   fun sys {_ _ _} hEasy hDef hSat hFast =>
     PNP.EasyWitnessWilliamsBridge.williams_nexp_ntime_hierarchy_bridge sys hEasy hDef hSat hFast,
   fun {_ _ _ _} H => PNP.EasyWitnessWilliamsBridge.williams_faster_sat_implies_circuit_lower_bound H⟩

/-! ## Pillar 4: Non-Uniform One-Bit Advice and Circuit Lower-Bound Bridges -/

/-- **Pillar 4 (`fs04_pillar4_nonuniform_advice_circuit_bridges`):**
Connects Fortnow–Santhanam's `1`-bit advice probabilistic time hierarchy to the repository's
non-uniform `1`-bit advice and polynomial-hierarchy circuit lower bounds:
1. Santhanam's unconditional `MA/1 ⊄ SIZE(n^k)` fixed-polynomial circuit lower bound
   (`PNP.SanthanamMA1LowerBound.santhanam_ma_advice1_circuit_lower_bound`).
2. Conditional PRG lift of Santhanam's lower bound to `NP/1 ⊄ SIZE(n^k)`
   (`PNP.SanthanamMA1LowerBound.prg_lifts_santhanam_to_np_advice1_lower_bound`).
3. Exact advice-elimination characterization (`AdviceFreeRegimeVerifier ↔ ∃ guard, RegimeGuardSound`)
   and explicit `MA/0` regime-spoofing disagreement witness
   (`PNP.SanthanamMA1LowerBound.advice_elimination_iff_regime_decidable`,
   `ma_zero_advice_regime_spoofing_obstruction`).
4. Constructive choice-free Kannan's theorem `Σ₂^P ⊄ SIZE(n^k)` infinitely often
   (`PNP.KannanTheorem.kannan_sigma2_circuit_lower_bound`,
   `constructive_single_kannan_theorem`). -/
theorem fs04_pillar4_nonuniform_advice_circuit_bridges :
    (∀ k : Nat, ∃ L : PNP.BinaryMachine.Word → Bool,
      PNP.ObliviousSymmetricKannan.InPolyMA_Advice1 L ∧
      ¬ PNP.SanthanamMA1LowerBound.InFixedPolySize L k) ∧
    (PNP.SanthanamMA1LowerBound.PolyTimePRGDerandomizesMA →
      ∀ k : Nat, ∃ L : PNP.BinaryMachine.Word → Bool,
        PNP.ObliviousSymmetricKannan.InPolyNP_Advice1 L ∧
        ¬ PNP.SanthanamMA1LowerBound.InFixedPolySize L k) ∧
    (∀ {V : Bool → PNP.BinaryMachine.Word → PNP.BinaryMachine.Word → Bool}
      {c k : Nat} {L : PNP.BinaryMachine.Word → Bool},
      PNP.SanthanamMA1LowerBound.AdviceFreeRegimeVerifier V c k L ↔
        ∃ guard : PNP.BinaryMachine.Word → Bool → Bool,
          PNP.SanthanamMA1LowerBound.RegimeGuardSound V c k L guard) ∧
    (∀ k : Nat, ∃ y₁ : PNP.BinaryMachine.Word,
      y₁.length = 2 ^ (k + 7) + 1 ∧
      PNP.SanthanamMA1LowerBound.tvQBF
        (y₁.take (PNP.SanthanamMA1LowerBound.santhanamUnpadLen y₁.length)) = false ∧
      PNP.SanthanamMA1LowerBound.santhanamHardSlice k y₁ = false ∧
      PNP.SanthanamMA1LowerBound.kannanSlice k y₁ = true) ∧
    (∀ c k : Nat, ∃ L : PNP.BinaryMachine.Word → Bool,
      PNP.KannanTheorem.InPolySigma2 L ∧
      ∀ N₀ : Nat, ∃ n ≥ N₀,
        ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize L n (c * (n + 1) ^ k)) ∧
    (∀ c k : Nat,
      PNP.KannanTheorem.InPolySigma2 (PNP.KannanTheorem.singleKannanLang c k) ∧
      ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize (PNP.KannanTheorem.singleKannanLang c k)
        (PNP.KannanTheorem.constructiveKannanWitness c k)
        (c * (PNP.KannanTheorem.constructiveKannanWitness c k + 1) ^ k) ∧
      ¬ (∀ n : Nat, PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
        (PNP.KannanTheorem.singleKannanLang c k) n (c * (n + 1) ^ k))) :=
  ⟨PNP.SanthanamMA1LowerBound.santhanam_ma_advice1_circuit_lower_bound,
   PNP.SanthanamMA1LowerBound.prg_lifts_santhanam_to_np_advice1_lower_bound,
   fun {V c k L} => (@PNP.SanthanamMA1LowerBound.advice_elimination_iff_regime_decidable V c k L).1,
   fun k => by
     obtain ⟨y₁, h1, h2, h3, h4, _⟩ :=
       (PNP.SanthanamMA1LowerBound.ma_zero_advice_regime_spoofing_obstruction k).2.2.1
     exact ⟨y₁, h1, h2, h3, h4⟩,
   PNP.KannanTheorem.kannan_sigma2_circuit_lower_bound,
   PNP.KannanTheorem.constructive_single_kannan_theorem⟩

/-! ## Capstone Synthesis: Fortnow–Santhanam Probabilistic Hierarchy Atlas -/

/-- **Capstone Theorem (`probabilistic_hierarchy_fs04_atlas`):**
Unites the entire four-module Fortnow–Santhanam (FOCS 2004) probabilistic time hierarchy
formalization with the repository's deterministic/nondeterministic time-hierarchy and
non-uniform circuit lower-bound libraries in a single zero-`sorry`, standard-axiom theorem:
1. **Probabilistic core & `0`-bit obstruction:** Chernoff–Hoeffding amplification, universal
   clocked simulation, and semantic diagonalization obstructions (`BPTIME` promise fragility).
2. **Fortnow–Santhanam hierarchies:** `BPTIME(n^c)/1 ⊊ BPTIME(n^{c+1})/1`,
   `PromiseBPTIME(n^c) ⊊ PromiseBPTIME(n^{c+1})`, `BPTIME(n^c)/a ⊊ BPTIME(n^{c+1})/(a + 1)`,
   `RTIME(n^c)/1 ⊊ RTIME(n^{c+1})/1`, and `ZPTIME(n^c)/1 ⊊ ZPTIME(n^{c+1})/1`, both
   model-independently and unconditionally on `concreteProbModel`.
3. **Time-hierarchy bridges:** deterministic clocked diagonalization (`ClockedDiagonal`),
   physical `BinaryMachine` `NTIME` delayed diagonalization (`WilliamsBinaryInstantiation`),
   and Williams's `NEXP` easy-witness bridge (`EasyWitnessWilliamsBridge`).
4. **Non-uniform advice & circuit lower-bound bridges:** Santhanam's `MA/1 ⊄ SIZE(n^k)` and
   `MA/0` regime-spoofing obstruction (`SanthanamMA1LowerBound`), together with constructive
   choice-free Kannan's theorem (`KannanTheorem`). -/
theorem probabilistic_hierarchy_fs04_atlas :
    (∀ (M : ProbAdviceMachine) (L : BitWord → Bool) (α : Nat → BitWord) (s : Nat),
      DecidesBPP M L α →
      DecidesWithError (majorityAmplify M (6 * s)) L α ((1 / 2 : ℚ) ^ s)) ∧
    (∀ (T : Nat → Nat) (D : ProbAdviceMachine) (α : Nat → BitWord) (witness : Nat → BitWord),
      (∀ i, 1 ≤ T (witness i).length) →
      (∀ i : Nat,
        accProb D (witness i) (α (witness i).length) =
        1 - accProb (concreteProbModel.toMachine (concreteProbModel.decode i) T)
          (witness i) (α (witness i).length)) →
      ¬ (∀ x : BitWord, HasBPPPromiseAt D x (α x.length))) ∧
    (∀ {S : ClockedProbModel}, HasFS04Closure S → ∀ {c : Nat}, 1 ≤ c →
      (∀ L, InBPTIME1 S (fun n => n ^ c) L → InBPTIME1 S (fun n => n ^ (c + 1)) L) ∧
      (∃ L : BitWord → Bool,
        InBPTIME1 S (fun n => n ^ (c + 1)) L ∧ ¬ InBPTIME1 S (fun n => n ^ c) L)) ∧
    (∀ {S : ClockedProbModel}, HasFS04Closure S → ∀ {c : Nat}, 1 ≤ c →
      (∀ P, InPromiseBPTIME S (fun n => n ^ c) P → InPromiseBPTIME S (fun n => n ^ (c + 1)) P) ∧
      (∃ P : PromiseProblem,
        InPromiseBPTIME S (fun n => n ^ (c + 1)) P ∧ ¬ InPromiseBPTIME S (fun n => n ^ c) P)) ∧
    (∀ {S : ClockedProbModel}, HasFS04Closure S → ∀ {c : Nat}, 1 ≤ c →
      (∀ L, InRTIME1 S (fun n => n ^ c) L → InRTIME1 S (fun n => n ^ (c + 1)) L) ∧
      (∃ L : BitWord → Bool,
        InRTIME1 S (fun n => n ^ (c + 1)) L ∧ ¬ InRTIME1 S (fun n => n ^ c) L)) ∧
    (∀ {S : ClockedZPPModel}, HasFS04ZPPClosure S → ∀ {c : Nat}, 1 ≤ c →
      (∀ L, InZPTIME1 S (fun n => n ^ c) L → InZPTIME1 S (fun n => n ^ (c + 1)) L) ∧
      (∃ L : BitWord → Bool,
        InZPTIME1 S (fun n => n ^ (c + 1)) L ∧ ¬ InZPTIME1 S (fun n => n ^ c) L)) ∧
    (∀ {c : Nat}, 1 ≤ c →
      (∀ L, InBPTIME1 concreteProbModel (fun n => n ^ c) L →
        InBPTIME1 concreteProbModel (fun n => n ^ (c + 1)) L) ∧
      (∃ L : BitWord → Bool,
        InBPTIME1 concreteProbModel (fun n => n ^ (c + 1)) L ∧
        ¬ InBPTIME1 concreteProbModel (fun n => n ^ c) L)) ∧
    (∀ {c : Nat}, 1 ≤ c →
      ∃ P : PromiseProblem,
        InPromiseBPTIME concreteProbModel (fun n => n ^ (c + 1)) P ∧
        ¬ InPromiseBPTIME concreteProbModel (fun n => n ^ c) P) ∧
    (∀ {t : Nat → Nat}, (∃ n₀, ∀ n ≥ n₀, t n ≤ 2 ^ (n / 3)) →
      ∃ L : PNP.BinaryMachine.Word → Bool,
        PNP.WilliamsBinaryInstantiation.InBM_NTIME (fun n => 2 ^ n) L ∧
        ¬ PNP.WilliamsBinaryInstantiation.InBM_NTIME t L) ∧
    (∀ k : Nat, ∃ L : PNP.BinaryMachine.Word → Bool,
      PNP.ObliviousSymmetricKannan.InPolyMA_Advice1 L ∧
      ¬ PNP.SanthanamMA1LowerBound.InFixedPolySize L k) ∧
    (∀ c k : Nat, ∃ L : PNP.BinaryMachine.Word → Bool,
      PNP.KannanTheorem.InPolySigma2 L ∧
      ∀ N₀ : Nat, ∃ n ≥ N₀,
        ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize L n (c * (n + 1) ^ k)) :=
  ⟨fs04_pillar1_probabilistic_machine_core.1,
   fs04_pillar1_probabilistic_machine_core.2.2.2.2.2,
   fs04_pillar2_bptime_rtime_zptime_hierarchies.1,
   fs04_pillar2_bptime_rtime_zptime_hierarchies.2.2.1,
   fs04_pillar2_bptime_rtime_zptime_hierarchies.2.2.2.2.1,
   fs04_pillar2_bptime_rtime_zptime_hierarchies.2.2.2.2.2.1,
   fs04_pillar2_bptime_rtime_zptime_hierarchies.2.2.2.2.2.2.1,
   fs04_pillar2_bptime_rtime_zptime_hierarchies.2.2.2.2.2.2.2.1,
   fs04_pillar3_deterministic_nondeterministic_time_bridges.2.2.1,
   fs04_pillar4_nonuniform_advice_circuit_bridges.1,
   fs04_pillar4_nonuniform_advice_circuit_bridges.2.2.2.2.1⟩

end PNP.ProbabilisticHierarchyFS04Atlas
