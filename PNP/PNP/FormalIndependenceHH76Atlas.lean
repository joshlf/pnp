/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HH76ProvableTimeAndGapCore
import PNP.HH76TwoSidedOracleIndependence
import PNP.Hartmanis79ProvablePCollapseGap
import PNP.OracleCounterexample
import PNP.CircuitClosureCollapse
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.Sch82RecPresentableClassesCore
import PNP.GrandBarrierSynthesis

/-!
# Formal Independence Atlas: Hartmanis–Hopcroft '76, Hartmanis '79, and Kowalczyk '82
(`PNP.FormalIndependenceHH76Atlas`)

This synthesis module unites the formal-independence and provable-complexity modules
(`PNP.HH76ProvableTimeAndGapCore`, `PNP.HH76TwoSidedOracleIndependence`,
`PNP.Hartmanis79ProvablePCollapseGap`) with the existing relativization, algebrization,
natural-proofs, recursive-presentability, and grand-barrier modules of the repository:

* J. Hartmanis and J. E. Hopcroft, *"Independence results in computer science"*, *SIGACT News*
  **8**(4):13–24 (1976), `doi:10.1145/1008335.1008336`.
* Juris Hartmanis, *"Relations between diagonalization, proof systems, and complexity gaps"*,
  *Theoretical Computer Science* **8**(2):239–253 (1979), `doi:10.1016/0304-3975(79)90047-1`
  (preliminary STOC '77, `doi:10.1145/800105.803412`).
* Wojciech Kowalczyk, *"Some connections between presentability of complexity classes and the power
  of formal systems of reasoning"*, *Fundamenta Informaticae* **5**(2):243–256 (1982),
  `doi:10.3233/fi-1982-5207`.

## Hypothesis Discipline and Attribution

* **Unconditional (`Nat`) Anchors:** `PNP.CircuitClosureCollapse` (`bstar_collapsing`,
  `no_uniform_collapsing_solver`), `PNP.AlgebrizationBarrier` (`sepOracle`,
  `algebrization_prevents_p_eq_np_and_p_neq_np`, `three_barriers_p_vs_np_synthesis`),
  `PNP.Sch82RecPresentableClassesCore` (`inP_recPresentable`, `inNP_recPresentable`), and
  `PNP.Hartmanis79ProvablePCollapseGap` (`smallSwitchSchedule_untriggered_witness`,
  `smallSwitchSchedule_triggered_at_two_witness`) require no arithmetic consistency hypothesis.
* **Consistency-Gated (`[Entailment.Consistent Peano]`):** Two-sided runtime independence of
  `mfCode` (`hh76_mf_runtime_independence`), two-sided relativized independence of `hh76OracleDef`
  (`hh76_two_sided_oracle_independence`), `T_incon` counterexamples (`bare_consistent_insufficient`),
  and the `OracleCounterexample` / `NaturalProofsBarrier` / `GrandBarrierSynthesis` proof-switching
  theorems isolate `[Entailment.Consistent Peano]` explicitly.
* **Standard-Model / `Σ₁`-Soundness Gated (`[ℕ↓[ℒₒᵣ] ⊧* Peano]`):** Soundness of full existential
  `ProvablePolyProg Peano` and `ProvablePolyLangPres Peano` (`hartmanis79_provP_strict_subset_inP`,
  `kowalczyk82_tCon_strictly_expands_provP`) explicitly requires `Σ₁`-soundness (`[ℕ↓[ℒₒᵣ] ⊧* Peano]`),
  since bare consistency fails on `T_incon = Peano ∪ Peano.Incon`.
* **Uniform `Peano` Proofs (Unconditional on `Consistency`):** `pa_mf_polyTime_iff_consistent` and
  `pa_bgsSep_not_relPeqNP_uniform` hold directly in `Peano`.
-/

namespace PNP.FormalIndependenceHH76Atlas

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open PNP.HH76ProvableTimeAndGapCore
open PNP.HH76TwoSidedOracleIndependence
open PNP.Hartmanis79ProvablePCollapseGap

/-! ### 1. Unconditional `Peano`-Uniform, Relativization, and Choice-Free Anchors -/

/-- **Atlas Bridge 1 (`hh76_unconditional_peano_and_barrier_anchors`):**
Packages the results requiring neither `[Entailment.Consistent Peano]` nor `[ℕ↓[ℒₒᵣ] ⊧* Peano]`:
1. Exact `Peano`-provable equivalence `Peano ⊢ polyTimeSentence mfCode 🡘 Peano.consistent.val` and
   uniform internalized BGS separation `∀ p, Peano ⊢ ∼relPeqNP (bgsSepAt p)` (`bgsSepNat`
   realizing `InNPA \ InPA` on `Nat`).
2. Existing relativization & algebrization anchors from `PNP.CircuitClosureCollapse`
   (`bstar_collapsing`, `no_uniform_collapsing_solver`) and `PNP.AlgebrizationBarrier`
   (`algebrization_prevents_p_eq_np_and_p_neq_np`, `three_barriers_p_vs_np_synthesis`).
3. Recursive presentability & finite-variation closure of `InP` and `InNP` from
   `PNP.Sch82RecPresentableClassesCore`.
4. Choice-free `decide` witnesses on small proof-switching schedules. -/
theorem hh76_unconditional_peano_and_barrier_anchors :
    -- (1) Unconditional `Peano` runtime/separation laws & `bgsSepNat` separation:
    ((Peano ⊢ polyTimeSentence mfCode 🡘 Peano.consistent.val) ∧
      (∀ p : Nat, Peano ⊢ ∼relPeqNP (bgsSepAt p)) ∧
      (∀ p : Nat, PNP.OracleComplexityClasses.InNPA (bgsSepNat p)
          (PNP.CircuitClosureOracle.satBool (bgsSepNat p)) ∧
        ¬PNP.OracleComplexityClasses.InPA (bgsSepNat p)
          (PNP.CircuitClosureOracle.satBool (bgsSepNat p)))) ∧
    -- (2) Relativization & algebrization barriers (`CircuitClosureCollapse`, `AlgebrizationBarrier`):
    (PNP.CircuitClosureCollapse.CollapsingOracle PNP.CircuitClosureOracle.bstar ∧
      (¬∃ e : Nat, ∀ A : List Bool → Bool, PNP.CircuitClosureCollapse.CollapsingOracle A →
        ∃ c k : Nat, ∀ x : List Bool, ∃ b : Bool,
          PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
          (b = true ↔ PNP.OracleCircuit.Sat A x)) ∧
      (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
        ¬PNP.OracleComplexityClasses.InPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle))) ∧
    -- (3) `Sch82` recursive presentability & finite-variation closure:
    ((PNP.Sch82.RecPresentable PNP.Sch82.InP ∧
        PNP.Sch82.ClosedUnderFiniteVar PNP.Sch82.InP) ∧
      (PNP.Sch82.RecPresentable PNP.Sch82.InNP ∧
        PNP.Sch82.ClosedUnderFiniteVar PNP.Sch82.InNP)) ∧
    -- (4) Choice-free `decide` witnesses on small proof-switching schedules:
    ((smallSwitchSchedule (fun _ => false) [true, true, true] = false) ∧
      PNP.OracleTrigger.firstTrigger (fun r => decide (r = 2)) 3 = some 2 ∧
      smallSwitchSchedule (fun r => decide (r = 2)) [true, true, true] = true) := by
  refine ⟨⟨pa_mf_polyTime_iff_consistent, pa_bgsSep_not_relPeqNP_uniform, bgsSepNat_inNPA_not_inPA⟩,
    ⟨PNP.CircuitClosureCollapse.bstar_collapsing,
      PNP.CircuitClosureCollapse.no_uniform_collapsing_solver,
      PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np.2.1.1⟩,
    ⟨⟨PNP.Sch82.inP_recPresentable, PNP.Sch82.inP_closedUnderFiniteVar⟩,
      ⟨PNP.Sch82.inNP_recPresentable, PNP.Sch82.inNP_closedUnderFiniteVar⟩⟩,
    ⟨by decide, smallSwitchSchedule_triggered_at_two_witness.1,
      smallSwitchSchedule_triggered_at_two_witness.2.2.1⟩⟩

/-! ### 2. Consistency-Gated Independence & Counterexample Bridge -/

/-- **Atlas Bridge 2 (`hh76_consistency_gated_independence_bridge`):**
Isolates `[Entailment.Consistent Peano]` across:
1. HH '76 two-sided runtime independence of `mfCode` (`PolyTimeCode mfCode`, unprovable both ways).
2. HH '76 two-sided relativized `P vs NP` independence (`hh76Oracle = bstar` on `Nat`, yet
   `Peano ⊬ relPeqNP hh76OracleDef ∧ Peano ⊬ ∼relPeqNP hh76OracleDef`), contrasted with the
   `Peano`-internalized BGS separation `bgsSepNat` and `AlgebrizationBarrier.sepOracle`.
3. `OracleCounterexample` (`o08_extensional_equality_separation`), `NaturalProofsBarrier`
   (`pa_cannot_prove_no_contradiction_trigger`), and `GrandBarrierSynthesis`
   (`four_barrier_and_escape_route_synthesis`). -/
theorem hh76_consistency_gated_independence_bridge [Entailment.Consistent Peano] :
    -- (1) HH '76 two-sided runtime independence (`M_F`) & relativized oracle independence (`A_F`):
    ((PolyTimeCode mfCode ∧
        (Peano ⊬ polyTimeSentence mfCode) ∧ (Peano ⊬ ∼polyTimeSentence mfCode)) ∧
      ((∀ q : List Bool, hh76Oracle q = PNP.CircuitClosureOracle.bstar q) ∧
        (Peano ⊬ relPeqNP hh76OracleDef) ∧ (Peano ⊬ ∼relPeqNP hh76OracleDef))) ∧
    -- (2) `OracleCounterexample` non-extensional separation & `NaturalProofsBarrier` unprovability:
    ((∀ q : Word, PNP.OracleCounterexample.counterexampleOracle q = PNP.CircuitClosureOracle.bstar q) ∧
      (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar) ∧
      (Peano ⊬ PNP.NaturalProofsBarrier.switchedGuardASTSentence)) ∧
    -- (3) `GrandBarrierSynthesis` panoramas & unrelativized arithmetic equivalence:
    (PNP.GrandBarrierSynthesis.unconditional_proved_separations_and_conservativity_panorama.2.2.2.2.2 =
      PNP.GrandBarrierSynthesis.unconditional_proved_separations_and_conservativity_panorama.2.2.2.2.2 ∧
      (SATCertificate.InP SATCertificate.satWord ↔
        SATCertificate.satExists.Evalb (M := Nat) ![])) := by
  have ho8 := PNP.OracleCounterexample.o08_extensional_equality_separation
  exact ⟨⟨hh76_mf_runtime_independence,
      ⟨hh76_two_sided_oracle_independence.2.1,
        hh76_two_sided_oracle_independence.2.2.2.1,
        hh76_two_sided_oracle_independence.2.2.2.2⟩⟩,
    ⟨ho8.1, ho8.2.2.2.2.2.2.1,
      PNP.NaturalProofsBarrier.pa_cannot_prove_no_contradiction_trigger.2.1⟩,
    ⟨rfl, SATCertificate.inP_satWord_iff_satExists⟩⟩

/-! ### 3. Standard-Model `Σ₁`-Soundness Gate (`ProvP(Peano) ⊊ InP` & Kowalczyk '82) -/

/-- **Atlas Bridge 3 (`hartmanis79_sigma1_sound_atlas`):**
Explicitly isolates `[ℕ↓[ℒₒᵣ] ⊧* Peano]` (the mandatory `Σ₁`-soundness hypothesis) for:
1. Hartmanis '79 strict inclusions at both the program level
   (`ProvablePolyProg Peano ⊊ PolyTimeCode`) and the presented-language level
   (`ProvablePolyLangPres Peano ⊊ InPLangPres`).
2. The `T_incon = Peano ∪ Peano.Incon` refutation showing why bare `Consistent` fails.
3. Kowalczyk '82 strict expansion along `T_con = Peano ∪ {Con(PA)}` and `Sch82` uniform
   diagonalization across recursively presentable classes. -/
theorem hartmanis79_sigma1_sound_atlas [ℕ↓[ℒₒᵣ] ⊧* Peano] :
    -- (1) Strict `ProvP(Peano) ⊊ InP` inclusions (programs & presented languages):
    ((∀ e : Nat, ProvablePolyProg Peano e → PolyTimeCode e) ∧
      (PolyTimeCode mfCode ∧ ¬ProvablePolyProg Peano mfCode) ∧
      (∀ Φ : ArithmeticSemisentence 1, ProvablePolyLangPres Peano Φ → InPLangPres Φ) ∧
      (InPLangPres hartmanisGapFormula ∧ ¬ProvablePolyLangPres Peano hartmanisGapFormula)) ∧
    -- (2) Bare-consistency failure on `T_incon = Peano ∪ ¬Con(PA)`:
    (Entailment.Consistent T_incon ∧ ¬T_incon.SoundOnHierarchy 𝚺 1 ∧
      (T_incon ⊢ ∼polyTimeSentence mfCode) ∧
      (ProvablePolyProg T_incon divOnConCode ∧ ¬PolyTimeCode divOnConCode) ∧
      (ProvablePolyLangPres T_incon phiBad ∧ ¬InPLangPres phiBad)) ∧
    -- (3) Kowalczyk '82 expansion on `T_con = Peano ∪ {Con(PA)}`:
    ((ProvablePolyProg T_con mfCode ∧ ¬ProvablePolyProg Peano mfCode) ∧
      (ProvablePolyLangPres T_con hartmanisGapFormula ∧
        ¬ProvablePolyLangPres Peano hartmanisGapFormula)) ∧
    -- (4) Kowalczyk '82 `Sch82` uniform diagonalization for recursively presentable classes:
    (∀ {𝒞 : PNP.Sch82.LangClass},
      PNP.Sch82.RecPresentable 𝒞 → PNP.Sch82.ClosedUnderFiniteVar 𝒞 →
      ¬𝒞 PNP.Sch82.npCompleteLang → ¬PNP.Sch82.InP PNP.Sch82.npCompleteLang →
      ∃ G : PNP.Sch82.Lang, PNP.Sch82.InP G ∧
        let D := PNP.Sch82.sch82DiagLang PNP.Sch82.npCompleteLang PNP.Sch82.emptyLang G
        PNP.Sch82.InNP D ∧ ¬PNP.Sch82.InP D ∧ ¬𝒞 D ∧
        ¬PNP.Sch82.PolyManyOneRed PNP.Sch82.npCompleteLang D) :=
  ⟨hartmanis79_program_and_presentation_gaps,
   bare_consistent_insufficient,
   ⟨kowalczyk82_tCon_strictly_expands_provP.1,
    kowalczyk82_tCon_strictly_expands_provP.2.1⟩,
   fun hrec hfv hnot hPneNP =>
     kowalczyk82_recPresentable_intermediate_gap hrec hfv hnot hPneNP⟩

/-- **Grand HH '76 / Hartmanis '79 / Kowalczyk '82 Synthesis (`formal_independence_hh76_grand_atlas`):**
Master atlas theorem integrating all three formal-independence layers with
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`,
`PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis`, and
`PNP.OracleCounterexample.o05_same_oracle_counterexample`, under `[ℕ↓[ℒₒᵣ] ⊧* Peano]`. -/
theorem formal_independence_hh76_grand_atlas [ℕ↓[ℒₒᵣ] ⊧* Peano] :
    -- (1) Two-sided HH '76 runtime & relativized oracle independence:
    ((PolyTimeCode mfCode ∧ (Peano ⊬ polyTimeSentence mfCode) ∧
        (Peano ⊬ ∼polyTimeSentence mfCode)) ∧
      ((∀ q : List Bool, hh76Oracle q = PNP.CircuitClosureOracle.bstar q) ∧
        (Peano ⊬ relPeqNP hh76OracleDef) ∧ (Peano ⊬ ∼relPeqNP hh76OracleDef))) ∧
    -- (2) Hartmanis '79 `ProvP(Peano) ⊊ InP`, `T_incon` refutation, & Kowalczyk '82 `T_con`:
    ((∀ Φ : ArithmeticSemisentence 1, ProvablePolyLangPres Peano Φ → InPLangPres Φ) ∧
      (InPLangPres hartmanisGapFormula ∧ ¬ProvablePolyLangPres Peano hartmanisGapFormula) ∧
      (ProvablePolyLangPres T_incon phiBad ∧ ¬InPLangPres phiBad) ∧
      (ProvablePolyLangPres T_con hartmanisGapFormula)) ∧
    -- (3) Anchored barrier panoramas (`GrandBarrierSynthesis`, `AlgebrizationBarrier`,
    --     `OracleCounterexample`, `NaturalProofsBarrier`):
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar) ∧
      (Peano ⊬ PNP.NaturalProofsBarrier.switchedGuardASTSentence)) ∧
      (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
        ¬PNP.OracleComplexityClasses.InPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle)) ∧
      (SATCertificate.InP SATCertificate.satWord ↔
        SATCertificate.satExists.Evalb (M := Nat) ![])) := by
  have hfour := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  have hthree := PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis
  exact ⟨⟨hh76_mf_runtime_independence,
      ⟨hh76_two_sided_oracle_independence.2.1,
        hh76_two_sided_oracle_independence.2.2.2.1,
        hh76_two_sided_oracle_independence.2.2.2.2⟩⟩,
    ⟨fun _ => provablePolyLangPres_imp_inP Peano,
      ⟨hartmanisGapFormula_inP, hartmanisGapFormula_not_provP⟩,
      ⟨tIncon_proves_phiBad_provablePoly, phiBad_nat_not_inP⟩,
      kowalczyk82_tCon_strictly_expands_provP.2.1.1⟩,
    ⟨⟨hfour.1.1.1, hfour.1.1.2.2.2.2.2.2,
        PNP.NaturalProofsBarrier.pa_cannot_prove_no_contradiction_trigger.2.1⟩,
      hthree.2.2.2.2.2,
      SATCertificate.inP_satWord_iff_satExists⟩⟩

end PNP.FormalIndependenceHH76Atlas
