/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.QuantifiedRATProofSystemCore
import PNP.QRATSimulatesQEFAndSeparations
import PNP.HenkinDQBFAndDependencyCalc

/-!
# Grand Synthesis Atlas for Quantified `RAT` and Henkin `DQBF` Proof Complexity

This module synthesizes the `QRAT` proof system, quantified Extended Frege simulations,
strict `QBF` hierarchy separations, `BBCP` barrier transfer, and Henkin-quantifier `DQBF`
dependency calculi into a single unified theorem `qrat_and_dqbf_proof_complexity_grand_atlas`:

1. **Quantified `RAT` Soundness Core** (`PNP.QuantifiedRATProofSystemCore`):
   - Stepwise Skolem-model preservation under `AT`, `QRATA`, `QRATE`, `QRATU`, `UR`, and
     clause deletion (`qrat_step_preserves_sat`).
   - Unconditional refutation soundness for core `QRATProof`, fresh existential padding
     `PaddedQRATProof`, and existential prefix extension `ExtQRATProof`.

2. **Simulation Power & Linear Benchmark Upper Bounds** (`PNP.QRATSimulatesQEFAndSeparations`):
   - `O(1)` `QRATA` Tseitin extension gadgets (`AND`, `EQ`, `XOR`, `IMP`).
   - Linear simulation of `Q-Res` and `QU-Res` (`≤ 2 * π.size`).
   - Linear `QRAT` / `PaddedQRATProof` refutations of `QParity_n`, `Equality_n`, `KBKF_n`, and
     `KBKF-lq_n`.
   - Unconditional quadratic `ExtQRAT` simulation of quantified Extended Frege (`QEFProof`) and
     quantified Frege (`QFregeProof`): `π'.size ≤ 16 * π.proofSize ^ 2`.

3. **Strict Separations & `BBCP` Barrier Transfer** (`PNP.QRATSimulatesQEFAndSeparations`):
   - Strict polynomial-simulation separations `Q-Res <ₚ ExtQRAT`, `QU-Res <ₚ ExtQRAT`,
     `LD-Q-Res` / `IR-calc` / `∀Exp+Res` exponential gaps, and fixed-depth
     `AC⁰-Frege + ∀-red <ₚ ExtQRAT`.
   - Unconditional transfer barrier (`qrat_superpoly_lb_implies_ef_or_circuit_lb`): any
     super-polynomial lower bound against `ExtQRATProof` on a polynomial-size `PCNF` family
     entails either an Extended Frege (`EF`) super-polynomial proof-size lower bound or a
     `P/poly` universal-strategy circuit lower bound.

4. **Henkin `DQBF` Semantics & Dependency Calculi** (`PNP.HenkinDQBFAndDependencyCalc`):
   - Faithful prenex embedding (`prenexQBF_to_dqbf_iff`), doubly-exponential Skolem truth-table
     characterization (`dqbf_skolem_table_bound`), and decidable evaluation
     (`evalDQBFBool_eq_true_iff`).
   - Soundness of `DQ-Res` and `DQU-Res` (`dqres_sound`, `dqures_sound`), and soundness plus
     refutational completeness of `DQ-ForallExp+Res` (`dqForallExpRes_sound`,
     `dqForallExpRes_complete`).
   - Non-linear Henkin dependency separation on `nonLinearEqDQBF`: false under Henkin
     semantics, irrefutable by `DQ-Res`, true under every prenex linearization separating
     the two dependency cones, and witness to the unsoundness of dependency-blind `Q-Res`
     (`naive_qres_unsound_on_dqbf`).
-/

namespace PNP.QRATAndDQBFGrandAtlas

open PNP.QuantifiedRATProofSystemCore
open PNP.QRATSimulatesQEFAndSeparations
open PNP.HenkinDQBFAndDependencyCalc
open PNP.QBFProofComplexityCore
open PNP.QBFStrategyLowerBounds
open PNP.QBFStrategyAndSeparations
open PNP.QBFExpansionAndLDQResBounds
open PNP.QBFKBKFAndIRCalcBounds
open PNP.QBFKBKFLqLowerBound
open PNP.QBFIRCalcKBKFLowerBound
open PNP.QBFLatticeCompleteSeparations
open PNP.QBFSemanticHardFamilies
open PNP.ExtendedAndSubstitutionFrege
open PNP.QBFFregeStrategyCore
open PNP.QBFFregeParitySeparation
open PNP.QBFFregeHierarchySim
open PNP.QBFFregeCircuitStrategy
open PNP.QBFFregeGenuineTransfer
open PNP.IRMCalcCore
open PNP.LongDistanceQResCore
open PNP.QBFFregeAC0Compile (schemaMaxTree)

/-- **Pillar I — Quantified `RAT` Soundness Core:** stepwise Skolem-model preservation and
unconditional soundness of `QRATProof`, `PaddedQRATProof`, and `ExtQRATProof`. -/
theorem qrat_soundness_pillar :
    (∀ {P : Prefix} {F F' : List QClause} {s : QRATStep},
      s.apply P F = some F' → SkolemModel P F → SkolemModel P F') ∧
    (∀ {Φ : PCNF}, QRATProof Φ → evalPCNF Φ = false) ∧
    (∀ {Φ : PCNF}, PaddedQRATProof Φ → evalPCNF Φ = false) ∧
    (∀ {Φ : PCNF}, ExtQRATProof Φ → evalPCNF Φ = false) :=
  ⟨fun h hF => qrat_step_preserves_sat h hF,
   fun π => qratProof_sound π,
   fun π => paddedQRATProof_sound π,
   fun π => extQRATProof_sound π⟩

/-- **Pillar II — `QRAT` Extension Gadgets, Linear Refutations, and `QEF` Simulation:**
`O(1)` Tseitin `QRATA` gadgets (`AND`, `EQ`, `XOR`, `IMP`), linear `Q-Res`/`QU-Res` simulation,
linear refutations of `QParity_n`/`Equality_n`/`KBKF_n`/`KBKF-lq_n`, and unconditional
`QEFProof ≤_p ExtQRATProof` and `QFregeProof ≤_p ExtQRATProof`. -/
theorem qrat_simulation_pillar :
    (∀ {P : Prefix} {F : List QClause} {z : Nat} {l₁ l₂ : QLit},
      quantOf P z = some .exist → (∀ D ∈ F, ∀ k ∈ D, k.var ≠ z) →
      levelOf P l₁.var < levelOf P z → levelOf P l₂.var < levelOf P z →
      runQRAT P F (extAndSteps z l₁ l₂) = some (F ++ extAndClauses z l₁ l₂)) ∧
    (∀ {P : Prefix} {F : List QClause} {a : QLit} {c : Nat},
      quantOf P c = some .exist → (∀ D ∈ F, ∀ k ∈ D, k.var ≠ c) →
      levelOf P a.var < levelOf P c →
      runQRAT P F (extEqSteps a c) = some (F ++ extEqClauses a c)) ∧
    (∀ {P : Prefix} {F : List QClause} {a b c : Nat},
      quantOf P c = some .exist → (∀ D ∈ F, ∀ k ∈ D, k.var ≠ c) →
      levelOf P a < levelOf P c → levelOf P b < levelOf P c →
      runQRAT P F (extXorSteps a b c) = some (F ++ extXorClauses a b c)) ∧
    (∀ {P : Prefix} {F : List QClause} {a b : QLit} {z : Nat},
      quantOf P z = some .exist → (∀ D ∈ F, ∀ k ∈ D, k.var ≠ z) →
      levelOf P a.var < levelOf P z → levelOf P b.var < levelOf P z →
      runQRAT P F (extImpSteps a b z) = some (F ++ extImpClauses a b z)) ∧
    (∀ {Φ : PCNF} (π : QResProof Φ), ∃ π' : QRATProof Φ, π'.size ≤ 2 * π.size) ∧
    (∀ {Φ : PCNF} (π : QUResProof Φ), ∃ π' : QRATProof Φ, π'.size ≤ 2 * π.size) ∧
    (∀ {n : Nat}, 1 ≤ n → ∃ π : PaddedQRATProof (qparityPCNF n), π.size ≤ 10 * n) ∧
    (∀ n : Nat, ∃ π : QRATProof (equalityQBF n), π.size ≤ 3 * n + 1) ∧
    (∀ n : Nat, ∃ π : QRATProof (kbkfPCNF n), π.size ≤ 26 * n + 10) ∧
    (∀ n : Nat, ∃ π : QRATProof (kbkflqPCNF n), π.size ≤ 34 * n + 14) ∧
    (∀ {Φ : PCNF} (π : QEFProof Φ), ∃ π' : ExtQRATProof Φ, π'.size ≤ 16 * π.proofSize ^ 2) ∧
    (∀ {Φ : PCNF} (π : QFregeProof Φ), ∃ π' : ExtQRATProof Φ, π'.size ≤ 16 * π.proofSize ^ 2) :=
  ⟨fun hz hf h1 h2 => qrat_extension_and hz hf h1 h2,
   fun hc hf ha => qrat_extension_eq hc hf ha,
   fun hc hf ha hb => qrat_extension_xor hc hf ha hb,
   fun hz hf ha hb => qrat_extension_imp hz hf ha hb,
   fun π => qres_p_simulated_by_qrat π,
   fun π => qures_p_simulated_by_qrat π,
   fun hn => qrat_qparity_linear_refutation hn,
   qrat_equalityQBF_linear_refutation,
   qrat_kbkf_linear_refutation,
   qrat_kbkflq_linear_refutation,
   fun π => qef_p_simulated_by_extQRAT π,
   fun π => qfrege_p_simulated_by_extQRAT π⟩

/-- **Pillar III — Strict Separations Below `QRAT` and `BBCP` Transfer Barrier:**
strict polynomial-simulation separations of `Q-Res`, `QU-Res`, `LD-Q-Res`, `IR-calc`,
`∀Exp+Res`, and fixed-depth `AC⁰-Frege + ∀-red` below `ExtQRATProof`, together with the
`QRAT → EF ∨ P/poly` lower-bound barrier theorem. -/
theorem qrat_separation_and_barrier_pillar :
    ((∀ {Φ : PCNF} (π : QResProof Φ), ∃ π' : ExtQRATProof Φ, π'.size ≤ 2 * π.size) ∧
     (∀ n : Nat, ∃ π : ExtQRATProof (kbkfPCNF n), π.size ≤ 26 * n + 10) ∧
     (∀ n : Nat, ∃ π : ExtQRATProof (equalityQBF n), π.size ≤ 3 * n + 1) ∧
     (∀ n : Nat, ∀ π : QResProof (kbkfPCNF n), 2 ^ n ≤ π.size) ∧
     (∀ n : Nat, ∀ π : QResProof (equalityQBF n), 2 ^ n ≤ π.size)) ∧
    ((∀ {Φ : PCNF} (π : QUResProof Φ), ∃ π' : ExtQRATProof Φ, π'.size ≤ 2 * π.size) ∧
     (∀ n : Nat, 1 ≤ n → ∃ π : ExtQRATProof (qparityPCNF n), π.size ≤ 10 * n) ∧
     (∀ n : Nat, ∃ π : ExtQRATProof (equalityQBF n), π.size ≤ 3 * n + 1) ∧
     (∀ A k : Nat, ∀ π : (n : Nat) → 1 ≤ n → QUResProof (qparityPCNF n),
       ¬ (∀ n (hn : 1 ≤ n), (π n hn).size ≤ A * (n + 2) ^ k)) ∧
     (∀ n : Nat, ∀ π : QUResProof (equalityQBF n), 2 ^ n ≤ π.size)) ∧
    (((∀ n : Nat, ∃ π : ExtQRATProof (kbkfPCNF n), π.size ≤ 26 * n + 10) ∧
      (∀ n : Nat, ∀ π : ForallExpResProof (kbkfPCNF n), 2 ^ n ≤ 2 * π.size + 1) ∧
      (∀ n : Nat, ∀ π : IRCalcProof (kbkfPCNF n), 2 ^ n ≤ π.size)) ∧
     ((∀ n : Nat, ∃ π : ExtQRATProof (kbkflqPCNF n), π.size ≤ 34 * n + 14) ∧
      (∀ n : Nat, ∀ π : LDQResProof (kbkflqPCNF n), 2 ^ n ≤ π.size)) ∧
     ((∀ n : Nat, ∃ π : ExtQRATProof (equalityQBF n), π.size ≤ 3 * n + 1) ∧
      (∀ n : Nat, ∀ π : ForallExpResProof (equalityQBF n), 2 ^ n ≤ π.size) ∧
      (∀ n : Nat, ∀ π : IRCalcProof (equalityQBF n), 2 ^ n ≤ π.size))) ∧
    ((∀ (d : Nat) {Φ : PCNF} (π : QAC0FregeProof d Φ),
      ∃ π' : ExtQRATProof Φ,
        π'.size ≤
          16 * (2 ^ 205 * schemaMaxTree * 8192 ^ (6 * d)) ^ 2 *
            (π.symbolSize + 4) ^ (96 * d + 146)) ∧
     (∀ n : Nat, 1 ≤ n → ∃ π : ExtQRATProof (qparityPCNF n), π.size ≤ 10 * n) ∧
     (∀ d A k : Nat, ∀ π : (n : Nat) → 1 ≤ n → QAC0FregeProof d (qparityPCNF n),
       ¬ (∀ n (hn : 1 ≤ n), (π n hn).symbolSize ≤ A * (n + 2) ^ k))) ∧
    (∀ (Φ : Nat → PCNF),
      (∃ (C₀ k₀ : Nat), ∀ n : Nat,
        (Φ n).qprefix.length + PForm.listFormSize (pcnfMatrixPForms (Φ n)) ≤ C₀ * (n + 2) ^ k₀) →
      ¬ HasPolyExtQRAT Φ →
      ¬ HasPolyQEF Φ ∧ ¬ HasPolyCircuitStrategyAndEF Φ ∧
      (∀ (S : ∀ n : Nat, CircuitUnivStrategy (Φ n)),
        (∃ C₁ k₁ : Nat, ∀ n : Nat, (S n).size ≤ C₁ * (n + 2) ^ k₁) →
        ¬ (∃ C₂ k₂ : Nat, ∀ n : Nat,
            ∃ π_ef : PEFDeriv (strategySubstHyps (Φ n) (S n)) PForm.bot,
              π_ef.proofSize ≤ C₂ * (n + 2) ^ k₂))) :=
  ⟨qRes_strictly_below_qrat,
   quRes_strictly_below_qrat,
   ldQRes_irCalc_forallExp_beaten_by_qrat,
   ac0FregeForallRed_strictly_below_qrat,
   qrat_superpoly_lb_implies_ef_or_circuit_lb⟩

/-- **Pillar IV — Henkin `DQBF` Semantics, Dependency Calculi, and Non-Linear Separation:**
faithful prenex embedding, Skolem truth-table bound and decidability, sound `DQ-Res` / `DQU-Res`,
sound and complete `DQ-ForallExp+Res`, `DQ-Res` incompleteness vs. `DQ-ForallExp+Res` completeness
and true prenex linearizations on `nonLinearEqDQBF`, and unsoundness of naive `Q-Res`. -/
theorem dqbf_henkin_and_calculi_pillar :
    (∀ Φ : PCNF, DQBFTrue (pcnfToDQBF Φ) ↔ evalPCNF Φ = true) ∧
    (∀ Φ : DQBF,
      (DQBFTrue Φ ↔ ∃ tbls : List (List Bool),
        tbls.length = Φ.existVars.length ∧
        (∀ (i : Nat) (hi : i < Φ.existVars.length),
          (tbls.getD i []).length = 2 ^ (Φ.depSet (Φ.existVars[i]'hi)).length) ∧
        skolemTablesSatisfy Φ tbls = true) ∧
      (∀ tbls : List (List Bool), tbls.length = Φ.existVars.length →
        (∀ (i : Nat) (hi : i < Φ.existVars.length),
          (tbls.getD i []).length = 2 ^ (Φ.depSet (Φ.existVars[i]'hi)).length) →
        (tbls.map List.length).sum ≤ Φ.existVars.length * 2 ^ Φ.univVars.length)) ∧
    (∀ Φ : DQBF, evalDQBFBool Φ = true ↔ DQBFTrue Φ) ∧
    (∀ {Φ : DQBF}, DQResProof Φ → DQBFFalse Φ) ∧
    (∀ {Φ : DQBF}, DQUResProof Φ → DQBFFalse Φ) ∧
    (∀ {Φ : DQBF}, DQForallExpResProof Φ → DQBFFalse Φ) ∧
    (∀ Φ : DQBF, DQBFFalse Φ → Nonempty (DQForallExpResProof Φ)) ∧
    (∀ {n : Nat}, 1 ≤ n → DQBFFalse (nonLinearEqDQBF n)) ∧
    (∀ {n : Nat}, 1 ≤ n →
      Nonempty (DQForallExpResProof (nonLinearEqDQBF n)) ∧
      (DQResProof (nonLinearEqDQBF n) → False)) ∧
    (∀ {n : Nat} (Φ : PCNF),
      Φ.matrix = nonLinearEqMatrix n →
      (∀ i < n, levelOf Φ.qprefix i < levelOf Φ.qprefix (2 * n)) →
      (∀ i < n, levelOf Φ.qprefix (n + i) < levelOf Φ.qprefix (2 * n + 1)) →
      quantOf Φ.qprefix (2 * n) = some .exist →
      quantOf Φ.qprefix (2 * n + 1) = some .exist →
      evalPCNF Φ = true) ∧
    (∀ {n : Nat}, 1 ≤ n →
      DQBFTrue (nonLinearEqTrueDQBF n) ∧ Nonempty (NaiveQResProof (nonLinearEqTrueDQBF n))) :=
  ⟨prenexQBF_to_dqbf_iff,
   dqbf_skolem_table_bound,
   evalDQBFBool_eq_true_iff,
   fun π => dqres_sound π,
   fun π => dqures_sound π,
   fun π => dqForallExpRes_sound π,
   dqForallExpRes_complete,
   fun hn => nonLinearEqDQBF_false hn,
   fun hn => dqres_incomplete_on_nonLinearEqDQBF hn,
   fun Φ hm hxy hzw hy hw => nonLinearEqDQBF_prenex_linearizations_true Φ hm hxy hzw hy hw,
   fun hn => naive_qres_unsound_on_dqbf hn⟩

/-- **Grand Synthesis Atlas (`QRAT` & Henkin `DQBF` Proof Complexity):**
unites all four pillars of quantified `RAT` and dependency `QBF` proof complexity:
1. Soundness of `QRAT`, existential padding, and prefix extension (`qrat_soundness_pillar`);
2. `O(1)` `QRATA` Tseitin gadgets, `Q-Res`/`QU-Res` linear simulations, linear benchmark
   refutations, and unconditional `QEF ≤_p ExtQRAT` and `QFrege ≤_p ExtQRAT`
   (`qrat_simulation_pillar`);
3. Strict separations of `Q-Res`, `QU-Res`, `LD-Q-Res`, `IR-calc`, `∀Exp+Res`, and
   `AC⁰-Frege + ∀-red` below `ExtQRAT` plus the `BBCP` barrier `QRAT → EF ∨ P/poly`
   (`qrat_separation_and_barrier_pillar`);
4. Faithful Henkin `DQBF` Skolem semantics, witness table bounds & decidability, soundness of
   `DQ-Res`/`DQU-Res`, completeness of `DQ-ForallExp+Res`, `nonLinearEqDQBF` separation, and
   unsoundness of naive `Q-Res` (`dqbf_henkin_and_calculi_pillar`). -/
theorem qrat_and_dqbf_proof_complexity_grand_atlas :
    ((∀ {P : Prefix} {F F' : List QClause} {s : QRATStep},
        s.apply P F = some F' → SkolemModel P F → SkolemModel P F') ∧
     (∀ {Φ : PCNF}, QRATProof Φ → evalPCNF Φ = false) ∧
     (∀ {Φ : PCNF}, PaddedQRATProof Φ → evalPCNF Φ = false) ∧
     (∀ {Φ : PCNF}, ExtQRATProof Φ → evalPCNF Φ = false)) ∧
    ((∀ {P : Prefix} {F : List QClause} {z : Nat} {l₁ l₂ : QLit},
        quantOf P z = some .exist → (∀ D ∈ F, ∀ k ∈ D, k.var ≠ z) →
        levelOf P l₁.var < levelOf P z → levelOf P l₂.var < levelOf P z →
        runQRAT P F (extAndSteps z l₁ l₂) = some (F ++ extAndClauses z l₁ l₂)) ∧
     (∀ {P : Prefix} {F : List QClause} {a : QLit} {c : Nat},
        quantOf P c = some .exist → (∀ D ∈ F, ∀ k ∈ D, k.var ≠ c) →
        levelOf P a.var < levelOf P c →
        runQRAT P F (extEqSteps a c) = some (F ++ extEqClauses a c)) ∧
     (∀ {P : Prefix} {F : List QClause} {a b c : Nat},
        quantOf P c = some .exist → (∀ D ∈ F, ∀ k ∈ D, k.var ≠ c) →
        levelOf P a < levelOf P c → levelOf P b < levelOf P c →
        runQRAT P F (extXorSteps a b c) = some (F ++ extXorClauses a b c)) ∧
     (∀ {P : Prefix} {F : List QClause} {a b : QLit} {z : Nat},
        quantOf P z = some .exist → (∀ D ∈ F, ∀ k ∈ D, k.var ≠ z) →
        levelOf P a.var < levelOf P z → levelOf P b.var < levelOf P z →
        runQRAT P F (extImpSteps a b z) = some (F ++ extImpClauses a b z)) ∧
     (∀ {Φ : PCNF} (π : QResProof Φ), ∃ π' : QRATProof Φ, π'.size ≤ 2 * π.size) ∧
     (∀ {Φ : PCNF} (π : QUResProof Φ), ∃ π' : QRATProof Φ, π'.size ≤ 2 * π.size) ∧
     (∀ {n : Nat}, 1 ≤ n → ∃ π : PaddedQRATProof (qparityPCNF n), π.size ≤ 10 * n) ∧
     (∀ n : Nat, ∃ π : QRATProof (equalityQBF n), π.size ≤ 3 * n + 1) ∧
     (∀ n : Nat, ∃ π : QRATProof (kbkfPCNF n), π.size ≤ 26 * n + 10) ∧
     (∀ n : Nat, ∃ π : QRATProof (kbkflqPCNF n), π.size ≤ 34 * n + 14) ∧
     (∀ {Φ : PCNF} (π : QEFProof Φ), ∃ π' : ExtQRATProof Φ, π'.size ≤ 16 * π.proofSize ^ 2) ∧
     (∀ {Φ : PCNF} (π : QFregeProof Φ), ∃ π' : ExtQRATProof Φ, π'.size ≤ 16 * π.proofSize ^ 2)) ∧
    (((∀ {Φ : PCNF} (π : QResProof Φ), ∃ π' : ExtQRATProof Φ, π'.size ≤ 2 * π.size) ∧
      (∀ n : Nat, ∃ π : ExtQRATProof (kbkfPCNF n), π.size ≤ 26 * n + 10) ∧
      (∀ n : Nat, ∃ π : ExtQRATProof (equalityQBF n), π.size ≤ 3 * n + 1) ∧
      (∀ n : Nat, ∀ π : QResProof (kbkfPCNF n), 2 ^ n ≤ π.size) ∧
      (∀ n : Nat, ∀ π : QResProof (equalityQBF n), 2 ^ n ≤ π.size)) ∧
     ((∀ {Φ : PCNF} (π : QUResProof Φ), ∃ π' : ExtQRATProof Φ, π'.size ≤ 2 * π.size) ∧
      (∀ n : Nat, 1 ≤ n → ∃ π : ExtQRATProof (qparityPCNF n), π.size ≤ 10 * n) ∧
      (∀ n : Nat, ∃ π : ExtQRATProof (equalityQBF n), π.size ≤ 3 * n + 1) ∧
      (∀ A k : Nat, ∀ π : (n : Nat) → 1 ≤ n → QUResProof (qparityPCNF n),
        ¬ (∀ n (hn : 1 ≤ n), (π n hn).size ≤ A * (n + 2) ^ k)) ∧
      (∀ n : Nat, ∀ π : QUResProof (equalityQBF n), 2 ^ n ≤ π.size)) ∧
     (((∀ n : Nat, ∃ π : ExtQRATProof (kbkfPCNF n), π.size ≤ 26 * n + 10) ∧
       (∀ n : Nat, ∀ π : ForallExpResProof (kbkfPCNF n), 2 ^ n ≤ 2 * π.size + 1) ∧
       (∀ n : Nat, ∀ π : IRCalcProof (kbkfPCNF n), 2 ^ n ≤ π.size)) ∧
      ((∀ n : Nat, ∃ π : ExtQRATProof (kbkflqPCNF n), π.size ≤ 34 * n + 14) ∧
       (∀ n : Nat, ∀ π : LDQResProof (kbkflqPCNF n), 2 ^ n ≤ π.size)) ∧
      ((∀ n : Nat, ∃ π : ExtQRATProof (equalityQBF n), π.size ≤ 3 * n + 1) ∧
       (∀ n : Nat, ∀ π : ForallExpResProof (equalityQBF n), 2 ^ n ≤ π.size) ∧
       (∀ n : Nat, ∀ π : IRCalcProof (equalityQBF n), 2 ^ n ≤ π.size))) ∧
     ((∀ (d : Nat) {Φ : PCNF} (π : QAC0FregeProof d Φ),
       ∃ π' : ExtQRATProof Φ,
         π'.size ≤
           16 * (2 ^ 205 * schemaMaxTree * 8192 ^ (6 * d)) ^ 2 *
             (π.symbolSize + 4) ^ (96 * d + 146)) ∧
      (∀ n : Nat, 1 ≤ n → ∃ π : ExtQRATProof (qparityPCNF n), π.size ≤ 10 * n) ∧
      (∀ d A k : Nat, ∀ π : (n : Nat) → 1 ≤ n → QAC0FregeProof d (qparityPCNF n),
        ¬ (∀ n (hn : 1 ≤ n), (π n hn).symbolSize ≤ A * (n + 2) ^ k))) ∧
     (∀ (Φ : Nat → PCNF),
       (∃ (C₀ k₀ : Nat), ∀ n : Nat,
         (Φ n).qprefix.length + PForm.listFormSize (pcnfMatrixPForms (Φ n)) ≤ C₀ * (n + 2) ^ k₀) →
       ¬ HasPolyExtQRAT Φ →
       ¬ HasPolyQEF Φ ∧ ¬ HasPolyCircuitStrategyAndEF Φ ∧
       (∀ (S : ∀ n : Nat, CircuitUnivStrategy (Φ n)),
         (∃ C₁ k₁ : Nat, ∀ n : Nat, (S n).size ≤ C₁ * (n + 2) ^ k₁) →
         ¬ (∃ C₂ k₂ : Nat, ∀ n : Nat,
             ∃ π_ef : PEFDeriv (strategySubstHyps (Φ n) (S n)) PForm.bot,
               π_ef.proofSize ≤ C₂ * (n + 2) ^ k₂)))) ∧
    ((∀ Φ : PCNF, DQBFTrue (pcnfToDQBF Φ) ↔ evalPCNF Φ = true) ∧
     (∀ Φ : DQBF,
       (DQBFTrue Φ ↔ ∃ tbls : List (List Bool),
         tbls.length = Φ.existVars.length ∧
         (∀ (i : Nat) (hi : i < Φ.existVars.length),
           (tbls.getD i []).length = 2 ^ (Φ.depSet (Φ.existVars[i]'hi)).length) ∧
         skolemTablesSatisfy Φ tbls = true) ∧
       (∀ tbls : List (List Bool), tbls.length = Φ.existVars.length →
         (∀ (i : Nat) (hi : i < Φ.existVars.length),
           (tbls.getD i []).length = 2 ^ (Φ.depSet (Φ.existVars[i]'hi)).length) →
         (tbls.map List.length).sum ≤ Φ.existVars.length * 2 ^ Φ.univVars.length)) ∧
     (∀ Φ : DQBF, evalDQBFBool Φ = true ↔ DQBFTrue Φ) ∧
     (∀ {Φ : DQBF}, DQResProof Φ → DQBFFalse Φ) ∧
     (∀ {Φ : DQBF}, DQUResProof Φ → DQBFFalse Φ) ∧
     (∀ {Φ : DQBF}, DQForallExpResProof Φ → DQBFFalse Φ) ∧
     (∀ Φ : DQBF, DQBFFalse Φ → Nonempty (DQForallExpResProof Φ)) ∧
     (∀ {n : Nat}, 1 ≤ n → DQBFFalse (nonLinearEqDQBF n)) ∧
     (∀ {n : Nat}, 1 ≤ n →
       Nonempty (DQForallExpResProof (nonLinearEqDQBF n)) ∧
       (DQResProof (nonLinearEqDQBF n) → False)) ∧
     (∀ {n : Nat} (Φ : PCNF),
       Φ.matrix = nonLinearEqMatrix n →
       (∀ i < n, levelOf Φ.qprefix i < levelOf Φ.qprefix (2 * n)) →
       (∀ i < n, levelOf Φ.qprefix (n + i) < levelOf Φ.qprefix (2 * n + 1)) →
       quantOf Φ.qprefix (2 * n) = some .exist →
       quantOf Φ.qprefix (2 * n + 1) = some .exist →
       evalPCNF Φ = true) ∧
     (∀ {n : Nat}, 1 ≤ n →
       DQBFTrue (nonLinearEqTrueDQBF n) ∧ Nonempty (NaiveQResProof (nonLinearEqTrueDQBF n)))) :=
  ⟨qrat_soundness_pillar,
   qrat_simulation_pillar,
   qrat_separation_and_barrier_pillar,
   dqbf_henkin_and_calculi_pillar⟩

end PNP.QRATAndDQBFGrandAtlas
