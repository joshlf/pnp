/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SublinearWitnessRefuterCore
import PNP.ApproxLinearSumXORLemmaCore
import PNP.AlmostEverywhereAC0THRLowerBoundCore
import PNP.MW18NQPNotInACC0AndCircuitSATCore
import PNP.CTW23DerandomizationVsRefutationCore
import PNP.ChenHiraharaRenS2EAvoidCore
import PNP.AlmostEverywhereHighLutz92Atlas
import PNP.KrajicekOliveiraRandFIAndCLOCore
import PNP.AlgebrizationBarrier
import PNP.MachineAlgebrizationBarrier
import PNP.GrandBarrierSynthesis

/-!
# Almost-Everywhere `ACC⁰ ∘ THR`, Rigid Matrices, `𝔽₂`-Degree, & `E^{NP}`-PRG Unified Atlas

This module is the fourth and flagship integration atlas of the Chen–Lyu–Williams (*FOCS '20*,
*Almost Everywhere Circuit Lower Bounds from Non-Trivial Derandomization*,
`doi:10.1109/focs46700.2020.00009`, `ECCC TR20-150`) formalization. It imports zero Mathlib
modules directly (`PNP.*` only), unifies M1–M3 (`SublinearWitnessRefuterCore`,
`ApproxLinearSumXORLemmaCore`, `AlmostEverywhereAC0THRLowerBoundCore`) with live `PNP` modules,
separates all Peano-free bridges from Peano consistency, and isolates
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to a single capstone theorem:

1. **Unified CLW20 Engine Synthesis (`Section 1`):**
   - Packages M1 `afsSublinearRefuter` + Theorem 1.12 sublinear-witness NTIME hierarchy, M2 Lemma
     6.2 + `[F2]` Appendix A rescaling correctness & negative counterexample + Theorem 1.14
     `[0,1]Sum ◦ 𝒞` XOR lemma, and M3 Theorems 1.1, 1.2, Corollary 1.3 (`ACC⁰_d[m] ◦ THR`),
     Theorem 1.5 (`P^{NP}` a.e. rigid matrices), Theorems 1.7–1.8 (`𝔽₂` probabilistic &
     deterministic correlation), and Theorems 1.9–1.10 (`E^{NP}`-PRGs & `i.o.-NPRG` for `MA`).
2. **Bridges to `MW18`, `CTW23` / `LPT24`, and `ChenHiraharaRenS2EAvoidCore` (`Section 2`):**
   - Lifts M1 sublinear `afsRefuter` and M3 `XorInapproxAE` cleanly into `ACC⁰` escapes, connects
     `MW18` quasi-polynomial `NQP ⊄ ACC⁰[m] ◦ THR` (`mw18_nqp_not_in_acc0_thr_from_poly_method`)
     with `CLW20` almost-everywhere `E^{NP}` average-case hardness, bridges `CTW23` `a.e.` vs `i.o.`
     refutation (`RefutedAE` / `RefutedIO` / `ctw23_io_strictly_weaker_than_ae`) and superfast `MA` /
     `prBPP` derandomization, and contrasts `CHR24` `S_2E/1` / `FZPP^{NP}` `AVOID` with `E^{NP}`-PRGs.
3. **Bridges to `AlmostEverywhereHighLutz92Atlas` & `KrajicekOliveiraRandFIAndCLOCore` (`Section 3`):**
   - Connects Peano-free Lutz `pspace`-measure-zero / `ESPACE` measure-`1` circuit lower bounds
     (`lutz92_nearMaxB2_bridge`, `lutz92_natural_proofs_bridge`, `lutz92_constructive_karp_lipton_bridge`,
     `lutz92_finite_automata_bridge`) and Krajíček–Oliveira monotone `CLO` / `R(LIN/𝔽₂)` Tseitin
     scoping (`krajicekOliveira_depth2_u3_v3_phase_transitions`, `krajicekOliveira_clo_mu_le_1_50_superpoly_lb`,
     `tseitin_collapse_vs_clique_coloring_clo_scoping`) with `CLW20` deterministic and
     probabilistic `𝔽₂`-degree & rigidity bounds.
4. **Peano-Free Four-Barrier Synthesis (`Section 4`):**
   - Unites all four formal barriers without any Peano consistency hypothesis: relativization &
     algebrization (`AlgebrizationBarrier.three_barriers_p_vs_np_synthesis` +
     `MachineAlgebrizationBarrier.machine_three_barriers_grand_synthesis`), Razborov–Rudich natural
     proofs vs. `firstHardTable` & white-box non-extensionality, indirect diagonalization (`Θ(T⁴)` /
     `barrierModel`), and the Williams `CAPP`/`n + G` frontier (`EasyWitnessWilliamsBridge`).
5. **Single Peano-Consistent Capstone (`Section 5`):**
   - Unites Sections 1–4 with `AlmostEverywhereHighLutz92Atlas.almost_everywhere_high_lutz92_atlas`
     and `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` under a single
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` assumption.
-/

set_option autoImplicit false

namespace PNP.AlmostEverywhereLowerBoundsAndPRGAtlas

/-- Binary input word (`List Bool`), aliased from `PNP.OracleCircuit.Word`. -/
abbrev Word := PNP.OracleCircuit.Word

/-! ## Section 1: Unified CLW20 Engine Synthesis (M1–M3) -/

section UnifiedCLW20Engine

/-- **Master CLW20 Engine Atlas (`clw20_unified_engine_atlas`):**
Unites every core deliverable across M1 (`SublinearWitnessRefuterCore`), M2
(`ApproxLinearSumXORLemmaCore`), and M3 (`AlmostEverywhereAC0THRLowerBoundCore`):
1. **M1 (`Def 4.2` / `Lemmas 4.3–4.5` / `Thm 1.12`):** Almost-everywhere sublinear-witness NTIME
   hierarchy (`NTIME[T] ⊄ i.o.-NTIMEGUESS[o(T), n/10]`) and explicit `O(n) = O(log 2^n)`-query
   adaptive `afsSublinearRefuter` with one-sided recovery (`afsRefuter_sound_onesided`).
2. **M2 (`Lemma 6.2` / `[F2]` Appendix A Fix / `Thm 1.14`):** `AND_d ◦ 𝒞` Average-of-Product error
   bound, exact `[F2]` rescaling `rCLW = (2 + δ)·ε / (2(1 - δ))`, concrete double-division-by-2
   negative witness (`clw20_f2_double_div_counterexample`), and `[0,1]Sum ◦ 𝒞` XOR lemma.
3. **M3 (`Thms 1.1–1.2` / `Cor 1.3` / `Thm 1.5` / `Thms 1.7–1.10`):** Gap-UNSAT → a.e. lower
   bounds + XOR-padding (`xorPad_preserves_inapprox`), `E^{NP}` a.e. `(1/2 + 2^{-n^ε})`
   inapproximability for `ACC⁰_d[m] ◦ THR` & `ACC⁰_d[m]`, `P^{NP}` a.e. rigid matrices (`Thm 1.5`
   with unconditional rank factorization & counting), a.e. `𝔽₂` probabilistic/deterministic degree
   bounds (`Thms 1.7–1.8`), and a.e. `E^{NP}`-PRGs + `i.o.-NPRG` MA derandomization (`Thms 1.9–1.10`). -/
theorem clw20_unified_engine_atlas :
    -- (1) M1: Sublinear-witness NTIME hierarchy & `O(log 2^n)`-query `afsSublinearRefuter`
    ((∀ T : Nat → Nat, (∃ n₀ : Nat, ∀ n ≥ n₀, n / 10 ≤ T n) →
        PNP.MW18EasyWitnessForNPAndNQPCore.InNTIME T (PNP.SublinearWitnessRefuterCore.afsLang T) ∧
        ∀ t : Nat → Nat, PNP.SublinearWitnessRefuterCore.IsClockDominated t T →
          ¬ PNP.SublinearWitnessRefuterCore.InIONTIMEGUESS t (fun n => n / 10)
            (PNP.SublinearWitnessRefuterCore.afsLang T)) ∧
      (∀ T t : Nat → Nat, ∀ hdom : PNP.SublinearWitnessRefuterCore.IsClockDominated t T,
        let R := PNP.SublinearWitnessRefuterCore.afsSublinearRefuter T t hdom
        ∀ M : PNP.SublinearWitnessRefuterCore.GuessMachine,
          M.guessBound = (fun n => n / 10) →
          PNP.SublinearWitnessRefuterCore.IsClockDominated M.timeBound t →
          ∃ n₀ : Nat, ∀ n ≥ n₀,
            (R.refute M n).1.length = n ∧
            ¬ (M.accepts (R.refute M n).1 ↔
              PNP.SublinearWitnessRefuterCore.afsLang T (R.refute M n).1 = true) ∧
            (R.refute M n).2 ≤ R.queryBound n)) ∧
    -- (2) M2: Lemma 6.2 Average-of-Product, `[F2]` rescaling fix + counterexample, & Thm 1.14
    ((∀ {𝒞 : PNP.MW18NQPNotInACC0AndCircuitSATCore.CircuitClass} (n : Nat)
        (estAnd : List 𝒞.Circ → ℚ)
        (Hs : List (PNP.ApproxLinearSumXORLemmaCore.LinearSumCircuit 𝒞))
        (_hHs : ∀ H ∈ Hs, H.varCount = n ∧ H.WellFormed)
        {ε : ℚ} (_hε : 0 ≤ ε)
        (_hest : ∀ Cs : List 𝒞.Circ, Cs.length = Hs.length → (∀ C ∈ Cs, 𝒞.varCount C = n) →
          |estAnd Cs - PNP.ApproxLinearSumXORLemmaCore.probWordRat n
            (PNP.ApproxLinearSumXORLemmaCore.andCircEval Cs)| ≤ ε),
        |PNP.ApproxLinearSumXORLemmaCore.avgProdEstimator estAnd Hs [] -
          PNP.ApproxLinearSumXORLemmaCore.avgWordRat n
            (PNP.ApproxLinearSumXORLemmaCore.evalProd Hs)| ≤
          PNP.ApproxLinearSumXORLemmaCore.l1NormProd Hs * ε) ∧
      (let δ : ℚ := 1 / 100
       let ε : ℚ := PNP.ApproxLinearSumXORLemmaCore.epsK δ 2
       let dy : ℚ := 1 / 2 + ε - PNP.ApproxLinearSumXORLemmaCore.etaStep δ ε
       |dy - 1 / 2| ≤ PNP.ApproxLinearSumXORLemmaCore.rCLW δ ε ∧
       |PNP.ApproxLinearSumXORLemmaCore.rescaleUnit
         (PNP.ApproxLinearSumXORLemmaCore.rCLW δ ε) dy -
         PNP.ApproxLinearSumXORLemmaCore.boolToRat true| < δ ∧
       δ < |PNP.ApproxLinearSumXORLemmaCore.rescaleUnit
         (PNP.ApproxLinearSumXORLemmaCore.rDoubleDiv δ ε) dy -
         PNP.ApproxLinearSumXORLemmaCore.boolToRat true|) ∧
      (∀ (𝒯 : PNP.ApproxLinearSumXORLemmaCore.TypicalCircuitClass) {δ : ℚ},
        0 < δ → δ < 1 / 2 →
        ∀ (k : Nat), 1 ≤ k → ∀ (n : Nat) (f : Word → Bool) (C : 𝒯.base.Circ),
          𝒯.base.varCount C = k * n →
          1 / 2 + PNP.ApproxLinearSumXORLemmaCore.epsK δ k ≤
            PNP.ApproxLinearSumXORLemmaCore.probWordRat (k * n)
              (fun x => 𝒯.base.eval C x ==
                PNP.ApproxLinearSumXORLemmaCore.fXor f k n x) →
          ∃ H : PNP.ApproxLinearSumXORLemmaCore.LinearSumCircuit 𝒯.base,
            H.varCount = n ∧ H.WellFormed ∧ H.IsUnitBounded ∧
            PNP.ApproxLinearSumXORLemmaCore.l1Dist H f < δ ∧
            H.l1Norm ≤
              1 / PNP.ApproxLinearSumXORLemmaCore.rCLW δ
                (PNP.ApproxLinearSumXORLemmaCore.epsK δ k))) ∧
    -- (3) M3: Gap-UNSAT (Thm 1.1), Average-Case `ACC⁰_d[m] ◦ THR` (Thm 1.2 / Cor 1.3),
    -- `P^{NP}` Rigid Matrices (Thm 1.5), & `E^{NP}`-PRG (Thm 1.9)
    ((∀ {𝒞 : PNP.MW18NQPNotInACC0AndCircuitSATCore.CircuitClass} {s tBound : Nat → Nat}
        (B : PNP.AlmostEverywhereAC0THRLowerBoundCore.CLW20GapUnsatBridge 𝒞 s tBound),
        PNP.AlmostEverywhereAC0THRLowerBoundCore.InENP B.hardLang ∧
        PNP.AlmostEverywhereAC0THRLowerBoundCore.EscapesAE 𝒞 s B.hardLang) ∧
      (∀ {m d : Nat} {𝒯 : PNP.ApproxLinearSumXORLemmaCore.TypicalCircuitClass}
        (_hbase : 𝒯.base = PNP.MW18NQPNotInACC0AndCircuitSATCore.acc0ThrCircuitClass m (d + 1))
        {sCirc : Nat → Nat} {kBlocks : Nat → Nat} {δ : ℚ}
        (S : PNP.AlmostEverywhereAC0THRLowerBoundCore.CLW20AvgCaseCAPPSystem 𝒯 sCirc kBlocks δ)
        {M_bound T_compile : Nat → Nat}
        (poly : PNP.MW18NQPNotInACC0AndCircuitSATCore.PolyMethodSymPlusCAPP
          (PNP.MW18NQPNotInACC0AndCircuitSATCore.acc0ThrCircuitClass m (d + 1))
          (fun r => sCirc r) (fun r => r / 4) M_bound T_compile)
        {sOut : Nat → Nat} {epsOut : Nat → ℚ},
        ((∀ n : Nat, S.threshold ≤ n → ∀ C : 𝒯.base.Circ,
            𝒯.base.varCount C = kBlocks n * n → 𝒯.base.size C ≤ sCirc n →
            PNP.ApproxLinearSumXORLemmaCore.probWordRat (kBlocks n * n)
              (fun x => 𝒯.base.eval C x == S.hardLang x) <
              1 / 2 + PNP.ApproxLinearSumXORLemmaCore.epsK δ (kBlocks n)) →
          PNP.AlmostEverywhereAC0THRLowerBoundCore.XorInapproxAE
            (PNP.MW18NQPNotInACC0AndCircuitSATCore.acc0ThrCircuitClass m (d + 1))
            (fun n => n + sOut n) epsOut S.hardLang) →
        PNP.AlmostEverywhereAC0THRLowerBoundCore.InENP S.hardLang ∧
        PNP.AlmostEverywhereAC0THRLowerBoundCore.XorInapproxAE
          (PNP.MW18NQPNotInACC0AndCircuitSATCore.acc0CircuitClass m d) sOut epsOut S.hardLang ∧
        (∀ C : (PNP.MW18NQPNotInACC0AndCircuitSATCore.acc0ThrCircuitClass m (d + 1)).Circ,
          (PNP.MW18NQPNotInACC0AndCircuitSATCore.acc0ThrCircuitClass m (d + 1)).size C ≤
            sCirc ((PNP.MW18NQPNotInACC0AndCircuitSATCore.acc0ThrCircuitClass m (d + 1)).varCount C) →
          let capp := PNP.MW18NQPNotInACC0AndCircuitSATCore.polyMethodSymPlus_to_nontrivialCAPP poly
          |(capp.estimate C : ℚ) /
              (2 ^ ((PNP.MW18NQPNotInACC0AndCircuitSATCore.acc0ThrCircuitClass m (d + 1)).varCount C) : ℚ) -
            PNP.ApproxLinearSumXORLemmaCore.probWordRat
              ((PNP.MW18NQPNotInACC0AndCircuitSATCore.acc0ThrCircuitClass m (d + 1)).varCount C)
              ((PNP.MW18NQPNotInACC0AndCircuitSATCore.acc0ThrCircuitClass m (d + 1)).eval C)| ≤
            1 / (capp.errDenom : ℚ))) ∧
      (∀ {q : Nat} [Fact (Nat.Prime q)] {rBound sBound : Nat → Nat}
        (R : PNP.AlmostEverywhereAC0THRLowerBoundCore.CLW20RigidMatrixPNPSystem q rBound sBound),
        Nonempty (PNP.AlmostEverywhereAC0THRLowerBoundCore.PNPMxWitness R.genWord) ∧
        (∀ n ≥ R.threshold,
          PNP.AlmostEverywhereAC0THRLowerBoundCore.IsRigidMatrix
            n (rBound n) (sBound n) (ZMod q) (R.decodeMat n (R.genWord n)))) ∧
      (∀ {L : Word → Bool} (_hENP : PNP.AlmostEverywhereAC0THRLowerBoundCore.InENP L)
        {sBound invEpsBound : Nat → Nat},
        (∀ n : Nat, ∀ C : PNP.MW18NQPNotInACC0AndCircuitSATCore.b2CircuitClass.Circ,
          PNP.MW18NQPNotInACC0AndCircuitSATCore.b2CircuitClass.varCount C = n →
          PNP.MW18NQPNotInACC0AndCircuitSATCore.b2CircuitClass.size C ≤ sBound n →
            PNP.ApproxLinearSumXORLemmaCore.probWordRat n
              (fun x => PNP.MW18NQPNotInACC0AndCircuitSATCore.b2CircuitClass.eval C x == L x) <
              1 / 2 + 1 / (invEpsBound n : ℚ)) →
        (∀ n, 1 ≤ invEpsBound n) →
        ∀ {q ℓ a s invEps : Nat} (hprime : Nat.Prime q) (hq : ℓ ≤ q),
          s + 3 * q ^ (a + 1) * 2 ^ a ≤ sBound ℓ →
          invEps * q ^ (a + 1) ≤ invEpsBound ℓ → 1 ≤ invEps →
          PNP.HardnessVsRandomnessNW.FoolsB2Circuits (q ^ 2) (q ^ (a + 1))
            (PNP.HardnessVsRandomnessNW.nwGen (ℓ := ℓ)
              (PNP.HardnessVsRandomnessNW.polyNWDesign q ℓ a hq hprime.pos)
              (fun v : Fin ℓ → Bool => L (PNP.HardnessVsRandomnessNW.finVecToWord v))) s invEps)) := by
  refine ⟨⟨fun T hT => PNP.SublinearWitnessRefuterCore.clw20_thm1_12_ae_sublinear_ntime_hierarchy T hT,
    fun T t hdom M hg hM => (PNP.SublinearWitnessRefuterCore.afsSublinearRefuter T t hdom).sound M hg hM⟩,
    ⟨fun {_} n estAnd Hs hHs {ε} hε hest =>
      PNP.ApproxLinearSumXORLemmaCore.avg_prod_capp_error_bound n estAnd Hs hHs hε hest,
     ⟨PNP.ApproxLinearSumXORLemmaCore.clw20_f2_double_div_counterexample.1,
      PNP.ApproxLinearSumXORLemmaCore.clw20_f2_double_div_counterexample.2.2.2.1,
      PNP.ApproxLinearSumXORLemmaCore.clw20_f2_double_div_counterexample.2.2.2.2.2⟩,
     fun 𝒯 {δ} hδ0 hδ1 k hk n f C hvc hacc => by
      obtain ⟨H, h1, h2, h3, h4, h5, _⟩ :=
        PNP.ApproxLinearSumXORLemmaCore.clw20_thm1_14_approx_lin_sum_xor_lemma 𝒯 hδ0 hδ1 k hk n f C hvc hacc
      exact ⟨H, h1, h2, h3, h4, h5⟩⟩,
    ⟨fun {_ _ _} B => PNP.AlmostEverywhereAC0THRLowerBoundCore.clw20_thm1_1_gap_unsat_implies_ae_lb B,
     fun {m d 𝒯} hbase {sCirc kBlocks δ} S {M_bound T_compile} poly {sOut epsOut} hLift => by
      obtain ⟨h1, _, h3, h4⟩ :=
        PNP.AlmostEverywhereAC0THRLowerBoundCore.clw20_cor1_3_enp_ae_acc0_thr_inapprox hbase S poly hLift
      exact ⟨h1, h3, h4⟩,
     fun {q _ rBound sBound} R =>
      ⟨(PNP.AlmostEverywhereAC0THRLowerBoundCore.clw20_thm1_5_pnp_ae_rigid_matrices R).1,
       (PNP.AlmostEverywhereAC0THRLowerBoundCore.clw20_thm1_5_pnp_ae_rigid_matrices R).2.1⟩,
     fun {L} hENP {sBound invEpsBound} hHard hinv {q ℓ a s invEps} hprime hq hs_le hinv_le hinv_ge =>
      PNP.AlmostEverywhereAC0THRLowerBoundCore.clw20_thm1_9_enp_ae_prg_acc0
        hENP hHard hinv hprime hq hs_le hinv_le hinv_ge⟩⟩

end UnifiedCLW20Engine

/-! ## Section 2: Bridges to `MW18`, `CTW23` / `LPT24`, and `ChenHiraharaRenS2EAvoidCore` -/

section ComplexityAndDerandomizationBridges

/-- **Sublinear Refuter to `CTW23` `i.o.`-vs-`a.e.` Bridge (`afsSublinearRefuter_to_ctw23_refutation`):**
Any `SublinearRefuter` produced by `afsSublinearRefuter T t hdom` generates length-indexed
almost-everywhere refuting inputs `(afsSublinearRefuter T t hdom).refute M n` for every faster
sublinear-witness `GuessMachine M ∈ NTIMEGUESS[t, n / 10]`, contrasted cleanly with
`CTW23.ctw23_io_strictly_weaker_than_ae` (`oddCorrectEvenFailProg` is `RefutedIO` yet `¬ RefutedAE`). -/
theorem afsSublinearRefuter_to_ctw23_refutation (T t : Nat → Nat)
    (hdom : PNP.SublinearWitnessRefuterCore.IsClockDominated t T)
    (M : PNP.SublinearWitnessRefuterCore.GuessMachine)
    (hg : M.guessBound = fun n => n / 10)
    (hM : PNP.SublinearWitnessRefuterCore.IsClockDominated M.timeBound t) :
    let R := PNP.SublinearWitnessRefuterCore.afsSublinearRefuter T t hdom
    (∃ n₀ : Nat, ∀ n ≥ n₀,
      (R.refute M n).1.length = n ∧
      ¬ (M.accepts (R.refute M n).1 ↔
        PNP.SublinearWitnessRefuterCore.afsLang T (R.refute M n).1 = true)) ∧
    ((∀ P : Word → Bool,
        PNP.CTW23DerandomizationVsRefutationCore.RefutedAE P →
        PNP.CTW23DerandomizationVsRefutationCore.RefutedIO P) ∧
      PNP.CTW23DerandomizationVsRefutationCore.RefutedIO (fun x =>
        decide (PNP.BinaryMachine.evaluate
          PNP.CTW23DerandomizationVsRefutationCore.oddCorrectEvenFailProg x (x.length + 1) ≠ some true)) ∧
      ¬ PNP.CTW23DerandomizationVsRefutationCore.RefutedAE (fun x =>
        decide (PNP.BinaryMachine.evaluate
          PNP.CTW23DerandomizationVsRefutationCore.oddCorrectEvenFailProg x (x.length + 1) ≠ some true))) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨n₀, hn₀⟩ := (PNP.SublinearWitnessRefuterCore.afsSublinearRefuter T t hdom).sound M hg hM
    exact ⟨n₀, fun n hn => ⟨(hn₀ n hn).1, (hn₀ n hn).2.1⟩⟩
  · exact ⟨PNP.CTW23DerandomizationVsRefutationCore.ctw23_io_strictly_weaker_than_ae.1,
      PNP.CTW23DerandomizationVsRefutationCore.ctw23_io_strictly_weaker_than_ae.2.1,
      PNP.CTW23DerandomizationVsRefutationCore.ctw23_io_strictly_weaker_than_ae.2.2.1⟩

/-- **Average-Case `XorInapproxAE` Implies Worst-Case `EscapesAE` & `¬ MW18.InACC0Size`
(`xorInapprox_implies_not_acc0_and_escapes`):**
Transfers any non-trivial `XorInapproxAE (acc0ThrCircuitClass m (d + 1)) (fun n => n + s n) eps L`
with `eps n < 1/2` into both `EscapesAE (acc0CircuitClass m d) s L` and `¬ MW18.InACC0Size m d s L`. -/
theorem xorInapprox_implies_not_acc0_and_escapes {m d : Nat} {s : Nat → Nat} {eps : Nat → ℚ}
    {L : Word → Bool}
    (hHard : PNP.AlmostEverywhereAC0THRLowerBoundCore.XorInapproxAE
      (PNP.MW18NQPNotInACC0AndCircuitSATCore.acc0ThrCircuitClass m (d + 1))
      (fun n => n + s n) eps L)
    (heps : ∃ n₁ : Nat, ∀ n ≥ n₁, eps n < 1 / 2) :
    PNP.AlmostEverywhereAC0THRLowerBoundCore.EscapesAE
      (PNP.MW18NQPNotInACC0AndCircuitSATCore.acc0CircuitClass m d) s L ∧
    ¬ PNP.MW18NQPNotInACC0AndCircuitSATCore.InACC0Size m d s L := by
  have hAcc0 := PNP.AlmostEverywhereAC0THRLowerBoundCore.avgCase_inapprox_acc0_of_acc0_thr hHard
  have hEsc := hAcc0.toEscapesAE heps
  refine ⟨hEsc, fun hIn => ?_⟩
  obtain ⟨n₀, hn₀⟩ := hEsc
  obtain ⟨C, hwf, hvc, hdep, hsz, heval⟩ := hIn n₀
  obtain ⟨x, hx, hne⟩ := hn₀ n₀ (le_refl n₀) ⟨C, hwf, hdep⟩ hvc hsz
  exact hne (heval x hx)

/-- **Master `MW18`, `CTW23` / `LPT24`, & `ChenHiraharaRenS2EAvoidCore` Synthesis
(`clw20_mw18_ctw23_chr24_bridge`):**
Unites:
1. **`MW18` vs. `CLW20`:** `NQP ⊄ ACC⁰[m] ◦ THR` & `symPlusSatTime_beats_quasipoly` (`MW18`)
   alongside `CLW20` almost-everywhere average-case `ACC⁰_d[m] ◦ THR` hardness;
2. **`CTW23` / `LPT24` Derandomization & Refutation:** `ctw23_capp_implies_ae_refutation`,
   `ct23_superfast_prbpp_derand`, `lpt24_exp_neq_bpp_iff_weak_kt_coding`, and
   `ctw23_io_strictly_weaker_than_ae`;
3. **`CHR24` `S_2E/1` & `FZPP^{NP}` `AVOID`:** `chr24_s2e_near_max_circuit_lb_and_avoid`,
   `pich_chr24_three_sharpness_contrasts`, and `pich_chr24_concrete_decide_witnesses` contrasted
   against `CLW20` `i.o.-NPRG` for `MATIME` (`clw20_thm1_10_io_nprg_and_ma_derand`). -/
theorem clw20_mw18_ctw23_chr24_bridge :
    -- (1) `MW18` `SYM⁺` beats brute force quasipolynomially & separates `NQP ⊄ ACC⁰[m] ◦ THR`:
    ((∀ {M_bound T_compile : Nat → Nat} {w : Nat},
        (∃ m₁ : Nat, ∀ m ≥ m₁, M_bound m ≤ 2 ^ (m / 4)) →
        (∃ m₂ : Nat, ∀ m ≥ m₂, T_compile m ≤ 2 ^ (m / 2)) →
        PNP.MW18NQPNotInACC0AndCircuitSATCore.BeatsBruteForceQuasipoly
          (PNP.WilliamsACC0Bridge.symPlusSatTime (fun m => m / 4) M_bound T_compile) w) ∧
      (∀ {m d k w : Nat} {sCAPP M_bound T_compile wSize tSmall tBig : Nat → Nat},
        PNP.MW18NQPNotInACC0AndCircuitSATCore.MW18AlgorithmicLBSystem
          (PNP.MW18NQPNotInACC0AndCircuitSATCore.acc0ThrCircuitClass m d)
          (PNP.MW18EasyWitnessForNPAndNQPCore.quasipolyBound k)
          sCAPP (PNP.WilliamsACC0Bridge.symPlusSatTime (fun r => r / 4) M_bound T_compile)
          wSize tSmall tBig w →
        PNP.MW18NQPNotInACC0AndCircuitSATCore.PolyMethodSymPlusCAPP
          (PNP.MW18NQPNotInACC0AndCircuitSATCore.acc0ThrCircuitClass m d)
          sCAPP (fun r => r / 4) M_bound T_compile →
        (∃ m₁ : Nat, ∀ r ≥ m₁, M_bound r ≤ 2 ^ (r / 4)) →
        (∃ m₂ : Nat, ∀ r ≥ m₂, T_compile r ≤ 2 ^ (r / 2)) →
        ∃ L : Word → Bool,
          PNP.MW18EasyWitnessForNPAndNQPCore.InNQP L ∧
          ¬ PNP.MW18NQPNotInACC0AndCircuitSATCore.InACC0ThrQuasipoly m d k L)) ∧
    -- (2) `CTW23` / `LPT24` `a.e.` refutation, superfast `prBPP` derandomization, & `WeakKtCoding`:
    ((PNP.CTW23DerandomizationVsRefutationCore.HasPolyCAPP → ∀ (c : Nat)
        (M : PNP.CTW23DerandomizationVsRefutationCore.BPTIMEFamily c),
        PNP.CTW23DerandomizationVsRefutationCore.EveryBPTIMERefutedAE c M) ∧
      (∀ {evalRecon : Nat → Word → Option Bool} {f : Word → Bool} {epsNum epsDen : Nat}
        (boot : PNP.CTW23DerandomizationVsRefutationCore.CT23SuperfastBootstrap
          evalRecon f epsNum epsDen),
        PNP.ChenTell21TargetedHSGBootstrapCore.AlmostAllInputsHard evalRecon f →
        ∀ {P : PNP.ChenTell21TargetedHSGBootstrapCore.PromiseProblem}
          (V : PNP.ChenTell21TargetedHSGBootstrapCore.PromiseBPPVerifier P)
          (timeBound : Nat → Nat),
          (∃ n₀ : Nat, ∀ x : Word, n₀ ≤ x.length →
            PNP.ChenTell21TargetedHSGBootstrapCore.TPRGFoolsInstance
              (boot.genFor V.ver V.randLen) V.ver x ∧
            (P.yes x → decide (((boot.genFor V.ver V.randLen).gen x).length ≤
              2 * (((boot.genFor V.ver V.randLen).gen x).filter (V.ver x)).length) = true) ∧
            (P.no x → decide (((boot.genFor V.ver V.randLen).gen x).length ≤
              2 * (((boot.genFor V.ver V.randLen).gen x).filter (V.ver x)).length) = false)) ∧
          (∀ n : Nat, 1 ≤ timeBound n →
            (boot.simTime timeBound n) ^ epsDen ≤
              boot.overheadC ^ epsDen * (timeBound n) ^ (epsDen + epsNum))) ∧
      ((PNP.CTW23DerandomizationVsRefutationCore.EXPNeqBPP →
          PNP.CTW23DerandomizationVsRefutationCore.WeakKtCoding) →
        (PNP.CTW23DerandomizationVsRefutationCore.EXPNeqBPP ↔
          PNP.CTW23DerandomizationVsRefutationCore.WeakKtCoding))) ∧
    -- (3) `CHR24` `S_2E/1` near-max bounds + `FZPP^{NP}` `AVOID` & `CLW20` `i.o.-NPRG`:
    ((∀ W : PNP.ChenHiraharaRenS2EAvoidCore.KortenIterativeWinWin,
        (∀ c ≥ 1, PNP.ChenHiraharaRenS2EAvoidCore.InExpS2Advice1 (W.hardLang c) ∧
          ∀ n ≥ W.threshold c,
            PNP.ChenHiraharaRenS2EAvoidCore.NearMaxBoolHardAt (W.hardLang c) c n) ∧
        (∀ G : PNP.IlangoLiWilliamsPV1SeparationCore.StretchGen,
          PNP.IlangoLiWilliamsPV1SeparationCore.IsAvoidWitness G (W.canonicalAvoid G))) ∧
      (∀ (qFn ℓFn aFn sFn : Nat → Nat),
        (∀ k, Nat.Prime (qFn k)) → (∀ k, ℓFn k ≤ qFn k) →
        (∀ k₀, ∃ k, k₀ ≤ k ∧ k₀ ≤ ℓFn k) →
        (witVer : Nat → Word → Bool) →
        (∀ k, ∃ Y : Word, Y.length = 2 ^ (ℓFn k) ∧ witVer k Y = true) →
        (∀ k (Y : Word), Y.length = 2 ^ (ℓFn k) → witVer k Y = true →
          PNP.HardnessVsRandomnessNW.IsAvgCaseHardB2 (ℓFn k)
            (sFn k + 3 * (qFn k) ^ (aFn k + 1) * 2 ^ (aFn k)) (6 * (qFn k) ^ (aFn k + 1))
            (fun v => Y.getD (PNP.SublinearWitnessRefuterCore.wordToNat
              (PNP.HardnessVsRandomnessNW.finVecToWord v)) false)) →
        ∀ k₀ : Nat, ∃ k : Nat, k₀ ≤ k ∧ k₀ ≤ ℓFn k ∧
          ∃ G : PNP.AlmostEverywhereAC0THRLowerBoundCore.NonDetPRG
              ((qFn k) ^ 2) ((qFn k) ^ (aFn k + 1)) (2 ^ (ℓFn k)) (sFn k) 6,
            (∃ w : Word, w.length = 2 ^ (ℓFn k) ∧ G.acc w = true))) := by
  refine ⟨⟨fun {_ _ _} hM hT =>
      PNP.MW18NQPNotInACC0AndCircuitSATCore.symPlusSatTime_beats_quasipoly hM hT,
    fun {_ _ _ _ _ _ _ _ _ _} sys poly hM hT =>
      PNP.MW18NQPNotInACC0AndCircuitSATCore.mw18_nqp_not_in_acc0_thr_from_poly_method sys poly hM hT⟩,
    ⟨fun hCAPP c M => PNP.CTW23DerandomizationVsRefutationCore.ctw23_capp_implies_ae_refutation hCAPP c M,
     fun {_ _ _ _} boot hAA {_} V tb =>
      PNP.CTW23DerandomizationVsRefutationCore.ct23_superfast_prbpp_derand boot hAA V tb,
     fun hDC => PNP.CTW23DerandomizationVsRefutationCore.lpt24_exp_neq_bpp_iff_weak_kt_coding hDC⟩,
    ⟨PNP.ChenHiraharaRenS2EAvoidCore.chr24_s2e_near_max_circuit_lb_and_avoid.2.2.2,
     fun qFn ℓFn aFn sFn hp hq hgr wv hex hAll k₀ => by
      obtain ⟨k, hk0, hlk, G, hacc, _⟩ :=
        PNP.AlmostEverywhereAC0THRLowerBoundCore.clw20_thm1_10_io_nprg_and_ma_derand
          qFn ℓFn aFn sFn hp hq hgr wv hex hAll k₀
      exact ⟨k, hk0, hlk, G, hacc⟩⟩⟩

end ComplexityAndDerandomizationBridges

/-! ## Section 3: Bridges to `AlmostEverywhereHighLutz92Atlas` & `KrajicekOliveiraRandFIAndCLOCore` -/

section LutzAndKrajicekBridges

/-- **Cross-Paradigm Almost-Everywhere Hardness Bridge (`clw20_lutz92_and_krajicek_oliveira_bridge`):**
Peano-free synthesis linking three almost-everywhere / proof-complexity lower-bound traditions:
1. **Lutz (`1992`) Measure-`1` Almost-Everywhere Bounds (`AlmostEverywhereHighLutz92Atlas`):**
   `pspace`-measure zero of `i.o.-P/poly` and regular languages, `ESPACE` measure-`1` a.e.
   `2^n / (c * n)` `B2` hardness (`lutz92_nearMaxB2_bridge`), explicit non-regular witness
   `aeHardExpSpaceLang ∈ InESPACE \ IOPPolyClass`, and high Shannon density `2 * uniformHits ≥ 2^(2^n)`.
2. **Krajíček–Oliveira (`2018`/`2023`) Monotone `CLO` & Proof-Complexity Scoping:**
   Exact `O(1)`/`Θ(n^2)`/`Θ(n^3)` phase transitions on `U_{n,3}` vs `V_{n,3}`, `2^(t-1)` &
   superpolynomial monotone `CLO` Clique–Coloring lower bounds at `μ ≤ 1/50`, contrasted with
   explicit polynomial-size `R(LIN/𝔽₂)` (`DAGResXorProof`) & `AC⁰[2]`-Frege Tseitin collapses.
3. **CLW20 Uniform Deterministic Almost-Everywhere `E^{NP}` / `P^{NP}` Bounds:**
   `clw20_thm1_7_enp_ae_prob_deg_lb` (probabilistic `𝔽₂`-degree), `clw20_thm1_8_f2_deg_correlation_lb`
   (`𝔽₂`-degree correlation), and `matrix_rank_le_factor_uv` + `rigid_matrix_exists_of_budget`
   (`Thm 1.5` `P^{NP}` a.e. rigid matrices). -/
theorem clw20_lutz92_and_krajicek_oliveira_bridge :
    -- (1) Lutz (1992) Peano-free measure-1 a.e. & explicit `ESPACE \ i.o.-P/poly` bridges:
    ((∀ c : Nat, 4 ≤ c →
        PNP.Lutz92SpaceBoundedMeasureAndCircuitCore.HasPSPACEMeasureOneIn
          PNP.Lutz92SpaceBoundedMeasureAndCircuitCore.InESPACE
          { L : PNP.Lutz92SpaceBoundedMeasureAndCircuitCore.Lang |
            ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n →
              PNP.NearMaxCircuitAndLinearBounds.NearMaxB2HardAt L c n }) ∧
      (PNP.Lutz92ExplicitAEWitnessCore.aeHardExpSpaceLang ∈
        PNP.Lutz92SpaceBoundedMeasureAndCircuitCore.InESPACE ∧
        PNP.Lutz92ExplicitAEWitnessCore.aeHardExpSpaceLang ∉
          PNP.Lutz92SpaceBoundedMeasureAndCircuitCore.IOPPolyClass) ∧
      (∀ {p q n : Nat}, 0 < q → 4 * p ≤ q → 5 ≤ n →
        2 ^ (2 ^ n) ≤ 2 * PNP.NaturalProofsBarrier.uniformHits
          (PNP.AlmostEverywhereHighLutz92Atlas.lutzHardTruthTableProp
            (fun k => (p * 2 ^ k) / (q * k))) n) ∧
      ¬ Language.IsRegular
        ({ x : Word | PNP.Lutz92ExplicitAEWitnessCore.aeHardExpSpaceLang x = true } :
          Language Bool)) ∧
    -- (2) Krajíček–Oliveira monotone `CLO` phase transitions & Tseitin collapse scoping:
    ((∀ {n : Nat}, 3 ≤ n →
        (∀ μ : PNP.KrajicekOliveiraRandFIAndCLOCore.UnitFrac,
          μ.lt PNP.KrajicekOliveiraRandFIAndCLOCore.UnitFrac.half →
          (∃ D : PNP.KrajicekOliveiraRandFIAndCLOCore.Depth2AdCLO n 3 1 μ, D.size = n.choose 3) ∧
          (∀ D : PNP.KrajicekOliveiraRandFIAndCLOCore.Depth2AdCLO n 3 1 μ, n.choose 3 ≤ D.size))) ∧
      (∀ (m : Nat) (hm : 2 ≤ m),
        ∃ δ : PNP.ResXorLinearAlgebraCore.DAGResXorProof
          (PNP.DAGResolutionWidthSize.gridTseitinCNF m hm),
          δ.size ≤ (10 * PNP.BussFregePHP.cnfSize
            (PNP.DAGResolutionWidthSize.gridTseitinCNF m hm) + 4) *
            (2 * m ^ 4 + 1) + 1) ∧
      (∀ A d : Nat, ∃ t : Nat, 3 ≤ t ∧
        let n := PNP.AlonBoppanaSunflowerApproxCore.abVertexThreshold t
        ∀ {q : Nat} (M : PNP.KrajicekOliveiraRandFIAndCLOCore.MonotoneCLO (n * n) q)
          (O : PNP.FiniteSearch.Assignment (n * n) → Fin q → Bool)
          (μ : PNP.KrajicekOliveiraRandFIAndCLOCore.UnitFrac),
          μ.le PNP.KrajicekOliveiraRandFIAndCLOCore.UnitFrac.oneFiftieth →
          PNP.KrajicekOliveiraRandFIAndCLOCore.IsCliqueColoringLocalOracle n (t ^ 2 + 1) (t ^ 2) q O μ →
          (∀ S ∈ PNP.MonotoneKWAndRazborovBarrier.allKCliques n (t ^ 2 + 1),
            M.eval O (PNP.MonotoneKWAndRazborovBarrier.cliqueAssign S) = true) →
          (∀ col : Fin n → Fin (t ^ 2),
            M.eval O (PNP.MonotoneKWAndRazborovBarrier.coloringAssign col) = false) →
          A * (n * n + 2) ^ d < M.size)) ∧
    -- (3) CLW20 probabilistic `𝔽₂`-degree & finite-field rank/rigidity complements:
    ((∀ {d s : Nat → Nat} {eps err : Nat → ℚ} {L : Word → Bool},
        PNP.AlmostEverywhereAC0THRLowerBoundCore.InENP L →
        (∀ n : Nat,
          PNP.AlmostEverywhereAC0THRLowerBoundCore.XorInapproxAE
            (PNP.AlmostEverywhereAC0THRLowerBoundCore.f2PolyCircuitClass (d n)) s eps L) →
        ∀ (n₀ : Nat),
        (∃ n₁ : Nat, ∀ n ≥ n₁,
          ∀ P : (PNP.AlmostEverywhereAC0THRLowerBoundCore.f2PolyCircuitClass (d n)).Circ,
            (PNP.AlmostEverywhereAC0THRLowerBoundCore.f2PolyCircuitClass (d n)).varCount P = n →
            (PNP.AlmostEverywhereAC0THRLowerBoundCore.f2PolyCircuitClass (d n)).size P ≤ s n →
            PNP.ApproxLinearSumXORLemmaCore.probWordRat n
              (fun x =>
                (PNP.AlmostEverywhereAC0THRLowerBoundCore.f2PolyCircuitClass (d n)).eval P x == L x) <
              1 / 2 + eps n) →
        (∀ n : Nat, 1 / 2 + eps n ≤ 1 - err n) →
        PNP.AlmostEverywhereAC0THRLowerBoundCore.InENP L ∧
        (∃ n₁ : Nat, ∀ n ≥ max n₀ n₁,
          ∀ dist : List (PNP.AlmostEverywhereAC0THRLowerBoundCore.f2PolyCircuitClass (d n)).Circ,
            dist ≠ [] →
            (∀ P ∈ dist,
              (PNP.AlmostEverywhereAC0THRLowerBoundCore.f2PolyCircuitClass (d n)).varCount P = n) →
            (∀ P ∈ dist,
              (PNP.AlmostEverywhereAC0THRLowerBoundCore.f2PolyCircuitClass (d n)).size P ≤ s n) →
            ((dist.map fun P => PNP.ApproxLinearSumXORLemmaCore.probWordRat n
              (fun x =>
                (PNP.AlmostEverywhereAC0THRLowerBoundCore.f2PolyCircuitClass (d n)).eval P x == L x)).sum) /
              (dist.length : ℚ) < 1 - err n)) ∧
      (∀ (n r s q : Nat) [Fact (Nat.Prime q)],
        q ^ (n * r) * q ^ (r * n) * (n * n * q + 1) ^ s < q ^ (n * n) →
        ∃ H : Matrix (Fin n) (Fin n) (ZMod q),
          PNP.AlmostEverywhereAC0THRLowerBoundCore.IsRigidMatrix n r s (ZMod q) H)) := by
  refine ⟨⟨fun c hc => (PNP.AlmostEverywhereHighLutz92Atlas.lutz92_nearMaxB2_bridge.1 c hc).2,
    PNP.AlmostEverywhereHighLutz92Atlas.lutz92_constructive_karp_lipton_bridge.2.1,
    fun {_ _ _} hq hpq hn => PNP.AlmostEverywhereHighLutz92Atlas.lutz92_natural_proofs_bridge.1 hq hpq hn,
    PNP.AlmostEverywhereHighLutz92Atlas.lutz92_finite_automata_bridge.2.2.2.2⟩,
    ⟨fun {_} hn => (PNP.KrajicekOliveiraRandFIAndCLOCore.krajicekOliveira_depth2_u3_v3_phase_transitions hn).2.2,
     PNP.KrajicekOliveiraRandFIAndCLOCore.tseitin_collapse_vs_clique_coloring_clo_scoping.2.1.1,
     PNP.KrajicekOliveiraRandFIAndCLOCore.tseitin_collapse_vs_clique_coloring_clo_scoping.2.2⟩,
    ⟨fun {_ _ _ _ _} hENP hHard n₀ hHardAt heps =>
      PNP.AlmostEverywhereAC0THRLowerBoundCore.clw20_thm1_7_enp_ae_prob_deg_lb
        hENP hHard n₀ hHardAt heps,
     fun n r s q _ hbud =>
      PNP.AlmostEverywhereAC0THRLowerBoundCore.rigid_matrix_exists_of_budget n r s q hbud⟩⟩

end LutzAndKrajicekBridges

/-! ## Section 4: Peano-Free Four-Barrier Synthesis -/

section PeanoFreeFourBarriers

/-- **Peano-Free Four-Barrier Synthesis (`clw20_peano_free_barriers_synthesis`):**
Assembles ALL four formal complexity barriers and their evasion routes **without** assuming Peano
consistency (`[propext, Classical.choice, Quot.sound]` only):
1. **Relativization & Algebrization (`AlgebrizationBarrier`, `MachineAlgebrizationBarrier`):**
   Both relativized and machine-grounded algebraic collapse (`NP^{\tilde{A}} ⊆ P^{\tilde{A}}`)
   and separation (`L_disj ∈ NP^A \ P^{\tilde{A}}/poly`), paired with white-box non-extensionality
   of `compileTableauWord`.
2. **Razborov–Rudich Natural Proofs (`NaturalProofsBarrier`):**
   Exclusion of constructive, large, `S`-useful properties against `PRFEnsemble`, bypassed cleanly
   by anti-large `firstHardTable` (`uniformHits = 1`).
3. **Indirect Diagonalization (`SATTimeSpaceTradeoff`):**
   Quartic unary tableau ceiling `200 * T^4`, exponent threshold `D^2 c (c+ε) ≥ 2`, and the explicit
   `barrierModel` satisfying `SATInDTIMESpace barrierModel 2 0`.
4. **Williams `CAPP` / `n + G` Tseitin Frontier (`EasyWitnessWilliamsBridge`):**
   `AlgorithmicLowerBoundHypothesis` impossibility and exact `< 2^n` active-variable characterization
   whose positive `PolyMethodSymPlusCAPP` side powers `CLW20` (`clw20_cor1_3_enp_ae_acc0_thr_inapprox`). -/
theorem clw20_peano_free_barriers_synthesis :
    -- (1) Machine-grounded Relativization & Algebrization + non-extensional tableau compilation:
    ((∀ L : Word → Bool,
        PNP.OracleComplexityClasses.InNPA PNP.CircuitClosureOracle.bstar L →
        PNP.OracleComplexityClasses.InPA PNP.CircuitClosureOracle.bstar L) ∧
      (PNP.MachineAlgebrizationCore.InAlgNP
          PNP.MachineAlgebrizationBarrier.sepAlgOracle
          (PNP.MachineAlgebrizationBarrier.lDisjLang PNP.MachineAlgebrizationBarrier.sepAlgOracle) ∧
        ¬ PNP.MachineAlgebrizationCore.InAlgPPoly
          (PNP.MachineAlgebrizationCore.mleExtFixed PNP.MachineAlgebrizationBarrier.sepAlgOracle)
          (PNP.MachineAlgebrizationBarrier.lDisjLang PNP.MachineAlgebrizationBarrier.sepAlgOracle)) ∧
      (∃ p₁ p₂ : PNP.BinaryMachine.Program,
        (∀ (x : Word) (m T : Nat) (w : Word), w.length = m →
          PNP.BinaryMachine.evaluate p₁ (x ++ w) T = PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
        (∀ (x : Word) (m T : Nat),
          PNP.SATCertificate.compileTableauWord p₁ x m T ≠
            PNP.SATCertificate.compileTableauWord p₂ x m T))) ∧
    -- (2) Razborov–Rudich Natural Proofs vs. `firstHardTable` anti-largeness (`uniformHits = 1`):
    ((∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
        PNP.NaturalProofsBarrier.UsefulAgainstBitSize
          (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
        (∀ n : Nat, S n + 1 ≤ 2 ^ n →
          PNP.NaturalProofsBarrier.uniformHits (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1))) ∧
    -- (3) Indirect Diagonalization Quartic Ceiling, `D^2 c (c+ε) ≥ 2`, & `barrierModel`:
    ((∀ (p : PNP.BinaryMachine.Program) (x : Word) (m T : Nat),
        200 * T ^ 4 ≤ (PNP.SATCertificate.compileTableauWord p x m T).length) ∧
      (∀ (D c ε a₀ : ℚ), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
        ¬ (D ^ 2 * c * (c + ε) < 2) ∧ ¬ (D ^ 3 * c ^ 2 * (c + ε) < 2)) ∧
      PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0) ∧
    -- (4) Williams `CAPP` / `n + G` Frontier (`EasyWitnessWilliamsBridge`):
    ((∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False) ∧
      (∀ {M : Nat} (f : PNP.FiniteSearch.Formula M) (n : Nat),
        PNP.WhiteBoxTableauDiagonal.evalOverVarsCount
          (PNP.WhiteBoxTableauDiagonal.activeVarsList f) < 2 ^ n ↔
          (PNP.WhiteBoxTableauDiagonal.usedVars f).card < n)) := by
  have halg := PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis
  have hmalg := PNP.MachineAlgebrizationBarrier.machine_three_barriers_grand_synthesis
  have hnp := halg.2.1
  refine ⟨⟨hmalg.1.1, ⟨hmalg.2.2.1.2.1.1, hmalg.2.2.1.2.1.2.1⟩, hnp.2.2⟩,
    ⟨hnp.1, hnp.2.1⟩,
    ⟨fun p x m T => (PNP.SATTimeSpaceTradeoff.compileTableauWord_quartic_lower_bound p x m T).2,
     fun D c ε a₀ hD hc hε ha =>
      let h := PNP.SATTimeSpaceTradeoff.indirect_diag_ceiling_barrier D c ε a₀ hD hc hε ha
      ⟨h.2.2.1, h.2.2.2.1⟩,
     PNP.SATTimeSpaceTradeoff.indirect_diag_barrier_model⟩,
    ⟨fun {_ _ _ _} => PNP.EasyWitnessWilliamsBridge.williams_faster_sat_implies_circuit_lower_bound,
     fun {_} f n => (PNP.EasyWitnessWilliamsBridge.active_var_vs_input_arity_frontier f n).1⟩⟩

end PeanoFreeFourBarriers

/-! ## Section 5: Single Peano-Consistent Grand Synthesis Capstone -/

section PeanoGrandCapstone

/-- **Grand Synthesis Capstone (`clw20_peano_grand_barrier_capstone`):**
The **sole** theorem in this atlas requiring `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`:
unites Sections 1–4 (`clw20_unified_engine_atlas`, `clw20_mw18_ctw23_chr24_bridge`,
`clw20_lutz92_and_krajicek_oliveira_bridge`, `clw20_peano_free_barriers_synthesis`) with
`AlmostEverywhereHighLutz92Atlas.almost_everywhere_high_lutz92_atlas` and
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` (including non-extensional
`Peano ⊬ counterexampleWordwiseEqBstar` and `switchedHardTable`). -/
theorem clw20_peano_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Unified CLW20 Engine (`M1` sublinear refuter, `M2` `[F2]` XOR lemma, `M3` a.e.
    -- `ACC⁰ ◦ THR` / rigidity / PRG):
    ((∀ T : Nat → Nat, (∃ n₀ : Nat, ∀ n ≥ n₀, n / 10 ≤ T n) →
        PNP.MW18EasyWitnessForNPAndNQPCore.InNTIME T (PNP.SublinearWitnessRefuterCore.afsLang T) ∧
        ∀ t : Nat → Nat, PNP.SublinearWitnessRefuterCore.IsClockDominated t T →
          ¬ PNP.SublinearWitnessRefuterCore.InIONTIMEGUESS t (fun n => n / 10)
            (PNP.SublinearWitnessRefuterCore.afsLang T)) ∧
      (let δ : ℚ := 1 / 100
       let ε : ℚ := PNP.ApproxLinearSumXORLemmaCore.epsK δ 2
       let dy : ℚ := 1 / 2 + ε - PNP.ApproxLinearSumXORLemmaCore.etaStep δ ε
       |dy - 1 / 2| ≤ PNP.ApproxLinearSumXORLemmaCore.rCLW δ ε ∧
       |PNP.ApproxLinearSumXORLemmaCore.rescaleUnit
         (PNP.ApproxLinearSumXORLemmaCore.rCLW δ ε) dy -
         PNP.ApproxLinearSumXORLemmaCore.boolToRat true| < δ ∧
       δ < |PNP.ApproxLinearSumXORLemmaCore.rescaleUnit
         (PNP.ApproxLinearSumXORLemmaCore.rDoubleDiv δ ε) dy -
         PNP.ApproxLinearSumXORLemmaCore.boolToRat true|) ∧
      (∀ {𝒞 : PNP.MW18NQPNotInACC0AndCircuitSATCore.CircuitClass} {s tBound : Nat → Nat}
        (B : PNP.AlmostEverywhereAC0THRLowerBoundCore.CLW20GapUnsatBridge 𝒞 s tBound),
        PNP.AlmostEverywhereAC0THRLowerBoundCore.InENP B.hardLang ∧
        PNP.AlmostEverywhereAC0THRLowerBoundCore.EscapesAE 𝒞 s B.hardLang) ∧
      (∀ {q : Nat} [Fact (Nat.Prime q)] {rBound sBound : Nat → Nat}
        (R : PNP.AlmostEverywhereAC0THRLowerBoundCore.CLW20RigidMatrixPNPSystem q rBound sBound),
        Nonempty (PNP.AlmostEverywhereAC0THRLowerBoundCore.PNPMxWitness R.genWord) ∧
        (∀ n ≥ R.threshold,
          PNP.AlmostEverywhereAC0THRLowerBoundCore.IsRigidMatrix
            n (rBound n) (sBound n) (ZMod q) (R.decodeMat n (R.genWord n))))) ∧
    -- (2) `MW18` + `CTW23` + `CHR24` + `KrajicekOliveira` + Peano-free Four Barriers:
    ((PNP.CTW23DerandomizationVsRefutationCore.HasPolyCAPP → ∀ (c : Nat)
        (M : PNP.CTW23DerandomizationVsRefutationCore.BPTIMEFamily c),
        PNP.CTW23DerandomizationVsRefutationCore.EveryBPTIMERefutedAE c M) ∧
      (∀ W : PNP.ChenHiraharaRenS2EAvoidCore.KortenIterativeWinWin,
        (∀ c ≥ 1, PNP.ChenHiraharaRenS2EAvoidCore.InExpS2Advice1 (W.hardLang c) ∧
          ∀ n ≥ W.threshold c,
            PNP.ChenHiraharaRenS2EAvoidCore.NearMaxBoolHardAt (W.hardLang c) c n) ∧
        (∀ G : PNP.IlangoLiWilliamsPV1SeparationCore.StretchGen,
          PNP.IlangoLiWilliamsPV1SeparationCore.IsAvoidWitness G (W.canonicalAvoid G))) ∧
      (∀ A d : Nat, ∃ t : Nat, 3 ≤ t ∧
        let n := PNP.AlonBoppanaSunflowerApproxCore.abVertexThreshold t
        ∀ {q : Nat} (M : PNP.KrajicekOliveiraRandFIAndCLOCore.MonotoneCLO (n * n) q)
          (O : PNP.FiniteSearch.Assignment (n * n) → Fin q → Bool)
          (μ : PNP.KrajicekOliveiraRandFIAndCLOCore.UnitFrac),
          μ.le PNP.KrajicekOliveiraRandFIAndCLOCore.UnitFrac.oneFiftieth →
          PNP.KrajicekOliveiraRandFIAndCLOCore.IsCliqueColoringLocalOracle n (t ^ 2 + 1) (t ^ 2) q O μ →
          (∀ S ∈ PNP.MonotoneKWAndRazborovBarrier.allKCliques n (t ^ 2 + 1),
            M.eval O (PNP.MonotoneKWAndRazborovBarrier.cliqueAssign S) = true) →
          (∀ col : Fin n → Fin (t ^ 2),
            M.eval O (PNP.MonotoneKWAndRazborovBarrier.coloringAssign col) = false) →
          A * (n * n + 2) ^ d < M.size) ∧
      PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0) ∧
    -- (3) Peano-Consistent `AlmostEverywhereHighLutz92Atlas` + `GrandBarrierSynthesis`:
    (((∀ {p q : Nat}, 0 < q → 4 * p ≤ q →
        PNP.Lutz92SpaceBoundedMeasureAndCircuitCore.HasPSPACEMeasureOneIn
          PNP.Lutz92SpaceBoundedMeasureAndCircuitCore.InESPACE
          (PNP.Lutz92SpaceBoundedMeasureAndCircuitCore.AEHardClass
            (fun n => (p * 2 ^ n) / (q * n)))) ∧
      (PNP.Lutz92ExplicitAEWitnessCore.aeHardExpSpaceLang ∈
        PNP.Lutz92SpaceBoundedMeasureAndCircuitCore.InESPACE ∧
        PNP.Lutz92ExplicitAEWitnessCore.aeHardExpSpaceLang ∉
          PNP.Lutz92SpaceBoundedMeasureAndCircuitCore.IOPPolyClass)) ∧
      ((FFL.FirstOrder.Arithmetic.Peano ⊬
          PNP.OracleCounterexample.counterexampleWordwiseEqBstar) ∧
        (PNP.SATCertificate.InNP (fun x => !PNP.SATCertificate.satWord x) ↔
          PNP.CoNPQuestionsAndKPT.coSatExists.Evalb (M := Nat) ![]))) := by
  have heng := clw20_unified_engine_atlas
  have hbr := clw20_mw18_ctw23_chr24_bridge
  have hlk := clw20_lutz92_and_krajicek_oliveira_bridge
  have hpf := clw20_peano_free_barriers_synthesis
  have hlutz := PNP.AlmostEverywhereHighLutz92Atlas.almost_everywhere_high_lutz92_atlas
  have hgbs := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨heng.1.1, heng.2.1.2.1, heng.2.2.1, heng.2.2.2.2.1⟩,
    ⟨hbr.2.1.1, hbr.2.2.1, hlk.2.1.2.2, hpf.2.2.1.2.2⟩,
    ⟨⟨fun {_ _} hq hpq => (hlutz.1.1 hq hpq).2, ⟨hlutz.2.1.1, hlutz.2.1.2.2⟩⟩,
      ⟨hgbs.1.1.2.2.2.2.2.2, hgbs.2.2.2.2.2.2⟩⟩⟩

end PeanoGrandCapstone

end PNP.AlmostEverywhereLowerBoundsAndPRGAtlas
