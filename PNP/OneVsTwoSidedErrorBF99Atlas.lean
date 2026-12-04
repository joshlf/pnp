/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BF99OneSidedTwoSidedCore
import PNP.BF99BPPInPRPSeparationCore
import PNP.BF99ProbabilisticErrorGapTheorem
import PNP.ClockedDiagonal
import PNP.HardnessVsRandomnessNW
import PNP.ConstructiveKarpLipton
import PNP.EasyWitnessWilliamsBridge
import PNP.SanthanamMA1LowerBound

set_option autoImplicit false

/-!
# Buhrman–Fortnow (1999) Synthesis Atlas: One-Sided Versus Two-Sided Error

This synthesis atlas unifies our four-module formalization of Harry Buhrman and Lance Fortnow,
*"One-Sided Versus Two-Sided Error in Probabilistic Computation"*, *STACS 1999*, LNCS 1563,
pp. 100–109 (`doi:10.1007/3-540-49116-3_9`), and bridges its relativizing inclusions and
relativized oracle separations to five live repository pillars:

1. **Clocked Diagonalization (`PNP.ClockedDiagonal`):**
   Connects explicit finite clocked diagonalization (`ClockedDiagonal.defeats_candidate`,
   `ClockedDiagonal.language_regular`, `ClockedDiagonal.tableMachine_correct_and_time`) with
   our stage-by-stage oracle diagonalizations (`bf99_oracle_bpp_not_in_rp_cup_corp`,
   `bf99_oracle_bpp_not_in_p_rp`).
2. **Hardness vs. Randomness (`PNP.HardnessVsRandomnessNW`):**
   Contrasts the relativized barrier `∃ B, BPP^B ⊄ P^{RP^B}` (showing relativizing techniques
   cannot eliminate two-sided error using a total-language `RP` oracle) against non-relativizing
   Nisan–Wigderson circuit-hardness derandomization (`nw_hardness_derandomizes_circuit_bpp`,
   `prg_derandomizes_circuit_bpp`).
3. **Constructive Karp–Lipton & Polynomial Hierarchy (`PNP.ConstructiveKarpLipton`):**
   Combines the relativizing Sipser–Gács–Lautemann inclusion `BPP^A ⊆ Σ_2^{P,A} ∩ Π_2^{P,A}` and
   zero-error shift-search inclusion `BPP^A ⊆ ZPP^{NP^A}` with constructive witness-circuit
   `Π_2 → Σ_2` collapse (`inPPoly_satWord_imp_pi2_iff_sigma2`) and unconditional circuit
   diagonalization (`diagonalHardLang_not_inPPoly`).
4. **Easy Witnesses, CAPP & Williams's Bridge (`PNP.EasyWitnessWilliamsBridge`):**
   Connects the promise-class collapse `PromiseRP^A ⊆ P^A → BPP^A = P^A` and the relativized
   promise-vs-language gap (`bf99_promise_vs_language_rp_gap`) with deterministic `CAPP`
   gap-CircuitSAT derandomization (`capp_decides_gap_circuitSAT`), the Impagliazzo–Kabanets–
   Wigderson easy-witness dichotomy (`ikw_easy_witness_dichotomy`), and Williams's algorithmic
   lower-bound bridge (`williams_faster_sat_implies_circuit_lower_bound`).
5. **Santhanam's `MA/1` Lower Bound (`PNP.SanthanamMA1LowerBound`):**
   Pairs Buhrman–Fortnow's relativizing `NP^{BPP^A} ⊆ NP^{PromiseRP^A}` and `BPP^A ⊆ ZPP^{NP^A}`
   inclusions with unconditional fixed-polynomial circuit lower bounds in `MA/1`
   (`santhanam_ma_advice1_circuit_lower_bound`) and PRG-driven derandomization of `MA/1` to `NP/1`
   (`prg_derandomizes_ma_advice1_to_np_advice1`).

## Honest Scope & Boundary Statement

- **Machine model:** All relativized complexity classes in `BF99OneSidedTwoSidedCore`,
  `BF99BPPInPRPSeparationCore`, and `BF99ProbabilisticErrorGapTheorem` are formalized over
  clocked adaptive oracle query-tree machines (`ProbOracleMachine`) with exact rational
  acceptance probability `accProb : ℚ` over uniform coin strings `Fin (2 ^ coinBound n)`.
- **Relativizing positive results (proved unconditionally for every oracle `A`):**
  `BPP^A ⊆ Σ_2^{P,A} ∩ Π_2^{P,A}`, `BPP^A ⊆ ZPP^{NP^A}`, `P^{BPP^A} ⊆ ZPP^{NP^A}`,
  `BPP^A ⊆ RP^{PromiseRP^A} ∩ coRP^{PromiseRP^A} = ZPP^{PromiseRP^A}`,
  `NP^{BPP^A} ⊆ NP^{PromiseRP^A} ⊆ NP^{PromiseBPP^A}`,
  `P^A = NP^A → BPP^A = P^A`, `NP^A = ZPP^A → BPP^A = ZPP^A`,
  `PromiseRP^A ⊆ P^A → BPP^A = P^A`, and `PromiseRP^A ⊆ coRP^A → BPP^A = ZPP^A`.
- **Relativized oracle separations (proved unconditionally over every countable
  `UniformOracleModel` and zero-hypothesis `concreteOracleModel`):**
  `∃ A, BPP^A ⊄ RP^A ∪ coRP^A`, `∃ B, BPP^B ⊄ P^{RP^B}`, and the simultaneous
  promise-vs-language dichotomy (`bf99_promise_vs_language_rp_gap`) proving that on a single
  oracle `B`, `BPP^B ⊆ RP^{PromiseRP^B}` holds while `BPP^B ⊄ P^{RP^B}`, `PromiseRP^B ⊄ P^B`,
  and `PromiseRP^B ⊄ coRP^B`.
- **Unclaimed / open directions:** The stronger self-referential oracle
  `∃ B, P^B = RP^B ∧ BPP^B ≠ P^B` (which additionally encodes all `RP^B` queries back into `B`)
  is not formalized here. In the unrelativized world, whether `P = RP` implies `P = BPP` (via
  non-relativizing methods) remains a major open problem in complexity theory.
-/

namespace PNP.OneVsTwoSidedErrorBF99Atlas

open PNP.BF99OneSidedTwoSidedCore
open PNP.BF99BPPInPRPSeparationCore
open PNP.BF99ProbabilisticErrorGapTheorem

/-! ## Section 1: Pillar Bridges to Live Repository Modules -/

/-- **Bridge 1 (`PNP.ClockedDiagonal`):** pairs finite explicit clocked diagonalization
(`ClockedDiagonal.defeats_candidate`, `ClockedDiagonal.language_regular`) with Buhrman–Fortnow's
relativized oracle diagonalizations (`BPP^A ⊄ RP^A ∪ coRP^A` and `BPP^B ⊄ P^{RP^B}`) over any
countable `UniformOracleModel`. -/
theorem bf99_clocked_diagonal_bridge (U : UniformOracleModel) :
    (∀ (run : PNP.ClockedDiagonal.Runs) (p w : Nat), w < p →
      ¬ PNP.ClockedDiagonal.CorrectWithinClock run (PNP.ClockedDiagonal.language run p) w) ∧
    (∀ (run : PNP.ClockedDiagonal.Runs) (p : Nat),
      _root_.Language.IsRegular
        ({input | PNP.ClockedDiagonal.language run p input = true} : _root_.Language Bool)) ∧
    (∃ A : Oracle, ∃ L : Language,
      InUniformBPP U A L ∧ ¬ InUniformRP U A L ∧ ¬ InUniformCoRP U A L) ∧
    (∃ B : Oracle, ∃ L : Language, InUniformBPP U B L ∧ ¬ InUniformP_RP U B L) :=
  ⟨fun run p w hw => PNP.ClockedDiagonal.defeats_candidate run p w hw,
   fun run p => PNP.ClockedDiagonal.language_regular run p,
   bf99_oracle_bpp_not_in_rp_cup_corp U,
   bf99_oracle_bpp_not_in_p_rp U⟩

/-- **Bridge 2 (`PNP.HardnessVsRandomnessNW`):** contrasts the relativized barrier
`∃ B, BPP^B ⊄ P^{RP^B}` (and relativizing upper bound `BPP^A ⊆ ZPP^{PromiseRP^A}`) against the
non-relativizing Nisan–Wigderson hardness-to-PRG derandomization of promise-`BPP` circuits
(`nw_hardness_derandomizes_circuit_bpp`, `prg_derandomizes_circuit_bpp`). -/
theorem bf99_nw_derandomization_bridge :
    (∀ (A : Oracle) (L : Language), InBPP A L → InZPP_PromiseRP A L) ∧
    (∃ B : Oracle, ∃ L : Language,
      InUniformBPP concreteOracleModel B L ∧ ¬ InUniformP_RP concreteOracleModel B L) ∧
    (∀ {n m d ℓ a s : Nat} (_hm : 1 ≤ m)
      {S : Fin m → Finset (Fin d)} (_hDes : PNP.HardnessVsRandomnessNW.IsNWDesign m d ℓ a S)
      {f : (Fin ℓ → Bool) → Bool}
      (_hHard : PNP.HardnessVsRandomnessNW.IsAvgCaseHardB2 ℓ (s + 3 * m * 2 ^ a) (6 * m) f)
      {C : PNP.NearMaxCircuitAndLinearBounds.B2Circuit} (_hCsz : C.size ≤ s)
      {prom : (Fin n → Bool) → Prop} {L : (Fin n → Bool) → Bool}
      (_hBPP : PNP.HardnessVsRandomnessNW.IsPromiseBPPCircuit n m C prom L),
      ∀ x : Fin n → Bool, prom x →
        PNP.HardnessVsRandomnessNW.derandBPP n d m
          (PNP.HardnessVsRandomnessNW.nwGen S f) C x = L x) ∧
    (∀ {n d m s : Nat} {G : (Fin d → Bool) → (Fin m → Bool)}
      (_hPRG : PNP.HardnessVsRandomnessNW.FoolsB2Circuits d m G s 6)
      {C : PNP.NearMaxCircuitAndLinearBounds.B2Circuit} (_hCsz : C.size ≤ s)
      {prom : (Fin n → Bool) → Prop} {L : (Fin n → Bool) → Bool}
      (_hBPP : PNP.HardnessVsRandomnessNW.IsPromiseBPPCircuit n m C prom L),
      ∀ x : Fin n → Bool, prom x →
        PNP.HardnessVsRandomnessNW.derandBPP n d m G C x = L x) :=
  ⟨fun _ _ h => bf99_bpp_subset_zpp_promise_rp h,
   bf99_concrete_oracle_bpp_not_in_p_rp,
   PNP.HardnessVsRandomnessNW.nw_hardness_derandomizes_circuit_bpp,
   PNP.HardnessVsRandomnessNW.prg_derandomizes_circuit_bpp⟩

/-- **Bridge 3 (`PNP.ConstructiveKarpLipton`):** combines relativizing Sipser–Gács–Lautemann
(`BPP^A ⊆ Σ_2^{P,A} ∩ Π_2^{P,A}`) and zero-error `NP`-oracle shift search (`BPP^A ⊆ ZPP^{NP^A}`)
with constructive witness-circuit `Π_2 → Σ_2` collapse under `NP ⊆ P/poly` and the unconditional
non-`P/poly` diagonal language. -/
theorem bf99_karp_lipton_ph_bridge (A : Oracle) :
    (∀ L : Language, InBPP A L → InSigma2 A L ∧ InPi2 A L ∧ InZPP_NP A L) ∧
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    (PNP.ConstructiveKarpLipton.InPPoly SATCertificate.satWord →
      ∃ c k : Nat, ∀ (n₁ n₂ : Nat) (φ : FiniteSearch.Formula (n₁ + n₂)),
        PNP.ConstructiveKarpLipton.evalPi2 n₁ n₂ φ = true ↔
          ∃ Cs : List OracleCircuit.Circuit,
            Cs.length = (SATCertificate.encodeFormula φ).length + 1 ∧
            (∀ (m : Nat) (hm : m < Cs.length),
              (OracleCircuit.encode Cs[m]).length ≤ c * (m + 1) ^ k) ∧
            ∀ (u : PNP.ConstructiveKarpLipton.Word) (hu : u.length = n₁),
              (PNP.ConstructiveKarpLipton.restrictMany φ u hu).eval
                (fun i => OracleCircuit.lookup
                  (PNP.ConstructiveKarpLipton.circuitSelfReduce Cs
                    (PNP.ConstructiveKarpLipton.restrictMany φ u hu)) i) = true) :=
  ⟨fun _ h =>
     ⟨(bpp_subset_sigma2_inter_pi2 h).1, (bpp_subset_sigma2_inter_pi2 h).2,
      bf99_bpp_subset_zpp_np h⟩,
   PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly,
   PNP.ConstructiveKarpLipton.inPPoly_satWord_imp_pi2_iff_sigma2⟩

/-- **Bridge 4 (`PNP.EasyWitnessWilliamsBridge`):** links Buhrman–Fortnow's promise-class
derandomization collapse (`PromiseRP^A ⊆ P^A → BPP^A = P^A`) and relativized promise-vs-language
gap (`bf99_promise_vs_language_rp_gap`) with deterministic `CAPP` gap-CircuitSAT decision, the
Impagliazzo–Kabanets–Wigderson easy-witness dichotomy, and Williams's algorithmic lower-bound
bridge. -/
theorem bf99_easy_witness_capp_bridge :
    (∀ (A : Oracle), PromiseRPInP A → ∀ L : Language, InBPP A L → InP A L) ∧
    (∀ (A : PNP.EasyWitnessWilliamsBridge.CAPPAlgorithm) (n : Nat) (C : OracleCircuit.Circuit),
      C.WellFormed → C.varCount = n →
      (PNP.EasyWitnessWilliamsBridge.acceptanceCount n C = 0 →
        BinaryMachine.evaluate A.prog (OracleCircuit.unary n ++ OracleCircuit.encode C)
          (A.c_run * ((OracleCircuit.unary n ++ OracleCircuit.encode C).length + 1) ^ A.k_run) =
            some false) ∧
      (5 * 2 ^ n ≤ 6 * PNP.EasyWitnessWilliamsBridge.acceptanceCount n C →
        BinaryMachine.evaluate A.prog (OracleCircuit.unary n ++ OracleCircuit.encode C)
          (A.c_run * ((OracleCircuit.unary n ++ OracleCircuit.encode C).length + 1) ^ A.k_run) =
            some true)) ∧
    (∀ (V : PNP.EasyWitnessWilliamsBridge.SuccinctTableVerifier) (S : Nat → Nat),
      (∃ x : PNP.EasyWitnessWilliamsBridge.Word,
        (∃ W : PNP.EasyWitnessWilliamsBridge.Word,
          PNP.EasyWitnessWilliamsBridge.AcceptsTable V x W = true) ∧
        ∀ C : OracleCircuit.Circuit,
          C.WellFormed → C.varCount = x.length → (OracleCircuit.encode C).length ≤ S x.length →
            PNP.EasyWitnessWilliamsBridge.AcceptsTable V x
              (PNP.ConstructiveKarpLipton.circuitTable x.length C) = false) ∨
      (∀ x : PNP.EasyWitnessWilliamsBridge.Word,
        (∃ W : PNP.EasyWitnessWilliamsBridge.Word,
          PNP.EasyWitnessWilliamsBridge.AcceptsTable V x W = true) ↔
        ∃ xs ∈ PNP.ConstructiveKarpLipton.wordsUpTo (S x.length),
          ∃ C : OracleCircuit.Circuit,
            OracleCircuit.parse xs = some C ∧ C.varCount = x.length ∧
            ∀ q ∈ PNP.ConstructiveKarpLipton.wordsOfLen x.length,
              V.check x q (PNP.ConstructiveKarpLipton.evalPure C) = true)) ∧
    (∀ {B S D_bound T_fast : Nat → Nat},
      PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False) :=
  ⟨fun _ h => bf99_promise_rp_in_p_implies_bpp_eq_p h,
   fun A n C hwf hvc => PNP.EasyWitnessWilliamsBridge.capp_decides_gap_circuitSAT A n C hwf hvc,
   fun V S => PNP.EasyWitnessWilliamsBridge.ikw_easy_witness_dichotomy V S,
   PNP.EasyWitnessWilliamsBridge.williams_faster_sat_implies_circuit_lower_bound⟩

/-- **Bridge 5 (`PNP.SanthanamMA1LowerBound`):** pairs Buhrman–Fortnow's relativizing
`NP^{BPP^A} ⊆ NP^{PromiseRP^A}` inclusion and `BPP^A ⊆ ZPP^{NP^A}` inclusion with Santhanam's
unconditional fixed-polynomial circuit lower bound for `MA/1` and PRG-based derandomization of
`MA/1` to `NP/1`. -/
theorem bf99_santhanam_ma1_bridge (A : Oracle) :
    (∀ L : Language, InNP_BPP A L → InNP_PromiseRP A L) ∧
    (∀ L : Language, InP_BPP A L → InZPP_NP A L) ∧
    (∀ k : Nat, ∃ L : PNP.SanthanamMA1LowerBound.Word → Bool,
      PNP.ObliviousSymmetricKannan.InPolyMA_Advice1 L ∧
      ¬ PNP.SanthanamMA1LowerBound.InFixedPolySize L k) ∧
    (PNP.SanthanamMA1LowerBound.PolyTimePRGDerandomizesMA →
      ∀ {L : PNP.SanthanamMA1LowerBound.Word → Bool},
        PNP.ObliviousSymmetricKannan.InPolyMA_Advice1 L →
        PNP.ObliviousSymmetricKannan.InPolyNP_Advice1 L) :=
  ⟨fun _ h => bf99_np_bpp_subset_np_promise_rp h,
   fun _ h => bf99_p_bpp_subset_zpp_np h,
   PNP.SanthanamMA1LowerBound.santhanam_ma_advice1_circuit_lower_bound,
   PNP.SanthanamMA1LowerBound.prg_derandomizes_ma_advice1_to_np_advice1⟩

/-! ## Section 2: Unified Capstone Synthesis Atlas -/

/-- **Unified Capstone (`one_vs_two_sided_error_bf99_atlas`):**
packages all four pillars of the Buhrman–Fortnow (1999) one-sided vs. two-sided probabilistic
error formalization together with the five live repository bridges:
1. Relativizing lattice & Sipser–Gács–Lautemann inclusion (`BPP^A ⊆ Σ_2^{P,A} ∩ Π_2^{P,A}`).
2. Relativizing Buhrman–Fortnow §3 inclusions & collapses (`BPP^A ⊆ ZPP^{NP^A}`,
   `P^{BPP^A} ⊆ ZPP^{NP^A}`, `BPP^A ⊆ ZPP^{PromiseRP^A}`, `NP^{BPP^A} ⊆ NP^{PromiseRP^A}`,
   `P^A = NP^A → BPP^A = P^A`, `NP^A = ZPP^A → BPP^A = ZPP^A`,
   `PromiseRP^A ⊆ P^A → BPP^A = P^A`, `PromiseRP^A ⊆ coRP^A → BPP^A = ZPP^A`).
3. Unconditional relativized oracle separations (`∃ A, BPP^A ⊄ RP^A ∪ coRP^A`,
   `∃ B, BPP^B ⊄ P^{RP^B}`) and the simultaneous promise-vs-language dichotomy
   (`bf99_promise_vs_language_rp_gap`) on `concreteOracleModel`.
4. Live bridges to `ClockedDiagonal`, `HardnessVsRandomnessNW`, `ConstructiveKarpLipton`,
   `EasyWitnessWilliamsBridge`, and `SanthanamMA1LowerBound`. -/
theorem one_vs_two_sided_error_bf99_atlas (A : Oracle) :
    -- Pillar 1: Basic relativizing lattice & Sipser–Gács–Lautemann
    (∀ L : Language,
      (InP A L → InZPP A L) ∧
      (InZPP A L ↔ InRP A L ∧ InCoRP A L) ∧
      (InRP A L → InBPP A L) ∧
      (InCoRP A L → InBPP A L) ∧
      (InRP A L → InNP A L) ∧
      (InBPP A L → InSigma2 A L ∧ InPi2 A L)) ∧
    -- Pillar 2: Buhrman–Fortnow §3 positive relativizing inclusions & collapses
    ((∀ L : Language, InBPP A L → InZPP_NP A L) ∧
     (∀ L : Language, InP_BPP A L → InZPP_NP A L) ∧
     (∀ L : Language, InBPP A L → InZPP_PromiseRP A L) ∧
     (∀ L : Language, InNP_BPP A L → InNP_PromiseRP A L) ∧
     ((∀ L : Language, InNP A L → InP A L) → ∀ L : Language, InBPP A L → InP A L) ∧
     ((∀ L : Language, InNP A L → InZPP A L) → ∀ L : Language, InBPP A L → InZPP A L) ∧
     (PromiseRPInP A → ∀ L : Language, InBPP A L → InP A L) ∧
     (PromiseRPInCoRP A → ∀ L : Language, InBPP A L → InZPP A L)) ∧
    -- Pillar 3: Relativized oracle separations & promise-vs-language dichotomy
    ((∃ A₁ : Oracle, ∃ L : Language,
        InUniformBPP concreteOracleModel A₁ L ∧
        ¬ InUniformRP concreteOracleModel A₁ L ∧
        ¬ InUniformCoRP concreteOracleModel A₁ L) ∧
     (∃ B : Oracle,
        (∀ L : Language, InUniformBPP concreteOracleModel B L →
          InRP_PromiseRP B L ∧ InZPP_NP B L) ∧
        (∃ L : Language,
          InUniformBPP concreteOracleModel B L ∧
          ¬ InUniformP_RP concreteOracleModel B L ∧
          ¬ InUniformRP concreteOracleModel B L ∧
          ¬ InUniformZPP concreteOracleModel B L ∧
          ¬ InUniformP concreteOracleModel B L) ∧
        ¬ UniformPromiseRPInP concreteOracleModel B ∧
        ¬ UniformPromiseRPInCoRP concreteOracleModel B)) ∧
    -- Pillar 4: Cross-pillar bridges (ClockedDiagonal, Karp–Lipton, Santhanam MA/1)
    ((∀ (run : PNP.ClockedDiagonal.Runs) (p w : Nat), w < p →
        ¬ PNP.ClockedDiagonal.CorrectWithinClock run (PNP.ClockedDiagonal.language run p) w) ∧
     (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
     (∀ k : Nat, ∃ L : PNP.SanthanamMA1LowerBound.Word → Bool,
        PNP.ObliviousSymmetricKannan.InPolyMA_Advice1 L ∧
        ¬ PNP.SanthanamMA1LowerBound.InFixedPolySize L k)) :=
  ⟨fun L => bf99_basic_lattice A L,
   bf99_positive_inclusions_summary A,
   ⟨bf99_concrete_oracle_bpp_not_in_rp_cup_corp, bf99_promise_vs_language_rp_gap⟩,
   ⟨fun run p w hw => PNP.ClockedDiagonal.defeats_candidate run p w hw,
    PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly,
    PNP.SanthanamMA1LowerBound.santhanam_ma_advice1_circuit_lower_bound⟩⟩

end PNP.OneVsTwoSidedErrorBF99Atlas
