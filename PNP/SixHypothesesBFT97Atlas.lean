/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BFT97SharpnessAndWitnessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Six Hypotheses in Search of a Theorem: Unified Atlas and Public Bridges

This capstone atlas unites all components of the formalization of Harry Buhrman, Lance Fortnow,
and Leen Torenvliet, *"Six Hypotheses in Search of a Theorem"* (*Proceedings of the Twelfth Annual
IEEE Conference on Computational Complexity (CCC '97)*, pp. 2–12,
`doi:10.1109/ccc.1997.612295`), and bridges them directly to five live public modules of the `PNP`
library:

1. **`PNP.FiniteAutomata` (`bft97_bridge_finite_automata`):**
   Compiles finite Sauer–Shelah candidate lists `sauerEnum M k excl` to exact DFAs and proves that
   every finite-list DFA decider `PNP.FiniteAutomata.decideWord words` unconditionally satisfies
   `InPOracle A`, `InPSelectiveOracle A`, and `InPMcConstOracle A 2` for every oracle `A`.
2. **`PNP.ComputablePeanoProof` (`bft97_bridge_computable_peano_proof`):**
   Links primitive-recursive Peano proof checking (`primrecPred_proof_peano`,
   `primrecRel_proof_peano`, `primrecPred_badCode`, `substNumeralNat_primrec`) with the
   unrelativized six-hypotheses implication web and parity-closed `PromiseUSAT ∈ P`.
3. **`PNP.CKSAPTimeEqPSPACETheorem` (`bft97_bridge_cks_aptime_pspace`):**
   Pairs alternating polynomial time (`APTIME`), `PSPACE`/`NPSPACE`, and `QBF`/`CVP`/`Σ_k`
   simulations with the collapsing oracle `A_eq` where all six hypotheses hold simultaneously.
4. **`PNP.SelfReduciblePSPACE` (`bft97_bridge_self_reducible_pspace`):**
   Contrasts BFT97's collapsing (`A_eq`), separating (`A₁`), and all-fail (`A_sep`) oracles
   against `bstarQBF_collapsing` and `no_uniform_qbf_collapsing_solver` (non-uniformity of
   collapsing solvers across oracles).
5. **`PNP.GrandBarrierSynthesis` (`bft97_bridge_grand_barrier_synthesis`):**
   Connects the full BFT97 implication DAG, relativized separations, tower-sparse bounded-information
   separation, and Ogihara `c < 1` vs `c ≥ 1` threshold to `seven_way_not_inP_satWord_equivalence`
   and `four_barrier_and_escape_route_synthesis`.

Finally, `bft97_six_hypotheses_grand_atlas` packages the entire six-module formalization into a
single top-level synthesis theorem.
-/

namespace PNP.SixHypothesesBFT97Atlas

open PNP.BFT97SixHypothesesAndSauerCore
open PNP.BFT97SauerBinarySearchCore
open PNP.BFT97ForwardImplicationDAGCore
open PNP.BFT97OracleSeparationsCore
open PNP.BFT97SharpnessAndWitnessTheorem
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-! ## Section 1: Bridge 1 — Finite Automata and Regular Sauer–Shelah Candidate Sets -/

/-- Every finite-list DFA decider `PNP.FiniteAutomata.decideWord words` lies in `P^A` for every
oracle `A`, witnessed by a single `.finiteWordMemOp words` primitive step. -/
theorem decideWord_inPOracle (A : Oracle) (words : List Word) :
    InPOracle A (PNP.FiniteAutomata.decideWord words) := by
  refine ⟨.prim (.finiteWordMemOp words), 3, 1, fun x => ?_⟩
  have heq : decide (x ∈ words) = PNP.FiniteAutomata.decideWord words x := by
    apply Bool.eq_iff_iff.mpr
    simp [PNP.FiniteAutomata.decideWord_iff]
  have hrun : RunsTo (.prim (.finiteWordMemOp words)) A x (3 * (x.length + 1) ^ 1)
      [PNP.FiniteAutomata.decideWord words x] :=
    RunsTo.prim_eq (.finiteWordMemOp words) A x [PNP.FiniteAutomata.decideWord words x]
      (by simp [evalPrim, heq]) (by simp; omega)
  exact hrun

/-- **Bridge 1 (`bft97_bridge_finite_automata`):**
Every finite list `words : List Word` compiles via `PNP.FiniteAutomata.compile` to an exact regular
DFA whose Boolean decider `decideWord words` unconditionally belongs to `P^A`, `P^A-sel`, and
`P^A-mc(2)` for every oracle `A`; in particular, every constructive Sauer–Shelah candidate list
`V := sauerEnum M k excl` (for any length-preserving exclusion map `excl`) is regular,
duplicate-free, bounded by `sauerBound M k`, and tight on `allTrueExcl`. -/
theorem bft97_bridge_finite_automata :
    (∀ (A : Oracle) (words : List Word),
      Language.IsRegular ({w | w ∈ words} : Language Bool) ∧
      (∀ w : Word, w ∈ (PNP.FiniteAutomata.compile words).accepts ↔ w ∈ words) ∧
      InPOracle A (PNP.FiniteAutomata.decideWord words) ∧
      InPSelectiveOracle A (PNP.FiniteAutomata.decideWord words) ∧
      InPMcConstOracle A 2 (PNP.FiniteAutomata.decideWord words)) ∧
    (∀ (M k : Nat) (excl : List Nat → Word),
      (∀ idx : List Nat, idx.length = k → (excl idx).length = k) →
      let V := sauerEnum M k excl
      Language.IsRegular ({w | w ∈ V} : Language Bool) ∧
      V.Nodup ∧ V.length ≤ sauerBound M k) ∧
    (∀ M k : Nat, (sauerEnum M k allTrueExcl).length = sauerBound M k) := by
  refine ⟨fun A words => ?_, fun M k excl hexcl => ?_, sauer_shelah_tight_hamming_ball⟩
  · have hP := decideWord_inPOracle A words
    have hSel := bft97_inP_implies_inPSelective A _ hP
    have hMc2 := bft97_inPSelective_implies_inPMc2 A _ hSel
    exact ⟨PNP.FiniteAutomata.list_language_regular words,
      PNP.FiniteAutomata.compile_accepts words, hP, hSel, hMc2⟩
  · exact ⟨PNP.FiniteAutomata.list_language_regular (sauerEnum M k excl),
      sauerEnum_nodup M k excl, sauerEnum_length_le M k excl hexcl⟩

/-! ## Section 2: Bridge 2 — Computable Peano Proof Checking and Unrelativized Implications -/

/-- **Bridge 2 (`bft97_bridge_computable_peano_proof`):**
Pairs primitive-recursive Peano proof verification (`PNP.ComputablePeanoProof`) with the
unrelativized BFT97 six-hypotheses implication DAG (`H1 → H2 → H3 → H4 → H5 ∧ H6`) and the
parity-closure `PromiseUSAT ∈ P` construction (`H6Oracle_parityClose`). -/
theorem bft97_bridge_computable_peano_proof :
    PrimrecPred (fun p : Nat × Nat => Proof Peano p.1 p.2) ∧
    PrimrecRel (Proof (V := Nat) Peano) ∧
    PrimrecPred PNP.FiniteObstruction.badCode ∧
    Primrec₂ PNP.ComputablePeanoProof.substNumeralNat ∧
    ((H1 → H2) ∧ (H2 → H3) ∧ (H3 → H4) ∧ (H4 → H5) ∧ (H4 → H6) ∧
     (H1 → H5 ∧ H6) ∧ (H2 → H5 ∧ H6) ∧ (H3 → H5 ∧ H6)) ∧
    (∀ T : Word → Bool, H6Oracle (parityClose T)) :=
  ⟨PNP.ComputablePeanoProof.primrecPred_proof_peano,
   PNP.ComputablePeanoProof.primrecRel_proof_peano,
   PNP.ComputablePeanoProof.primrecPred_badCode,
   PNP.ComputablePeanoProof.substNumeralNat_primrec,
   bft97_six_hypotheses_implication_dag_unrelativized,
   H6Oracle_parityClose⟩

/-! ## Section 3: Bridge 3 — Alternating Polynomial Time, `PSPACE`, and Collapsing Relativizations -/

/-- **Bridge 3 (`bft97_bridge_cks_aptime_pspace`):**
Unites the Chandra–Kozen–Stockmeyer `APTIME`/`PSPACE`/`QBF`/`CVP`/`Σ_k` simulation suite
(`PNP.CKSAPTimeEqPSPACETheorem`) with the relativizing BFT97 implication DAG and the collapsing
oracle `A_eq` where all six hypotheses hold simultaneously. -/
theorem bft97_bridge_cks_aptime_pspace :
    ((∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
     (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
       PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x))) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.CKSAPTimeEqPSPACETheorem.qbfATM.eval qs.length ⟨qs, f⟩ =
        PNP.SelfReduciblePSPACE.evalQBF qs f) ∧
    (∀ A : Oracle,
      (H1Oracle A → H2Oracle A) ∧ (H2Oracle A → H3Oracle A) ∧ (H3Oracle A → H4Oracle A) ∧
      (H4Oracle A → H5Oracle A) ∧ (H4Oracle A → H6Oracle A) ∧
      (H1Oracle A → H5Oracle A ∧ H6Oracle A) ∧ (H2Oracle A → H5Oracle A ∧ H6Oracle A) ∧
      (H3Oracle A → H5Oracle A ∧ H6Oracle A)) ∧
    (∃ A_eq : Oracle,
      H1Oracle A_eq ∧ H2Oracle A_eq ∧ H3Oracle A_eq ∧
      H4Oracle A_eq ∧ H5Oracle A_eq ∧ H6Oracle A_eq) :=
  ⟨⟨PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.1,
    PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.2⟩,
   PNP.CKSAPTimeEqPSPACETheorem.qbfATM_eval,
   bft97_six_hypotheses_implication_dag,
   bft97_exists_oracle_all_six_hold⟩

/-! ## Section 4: Bridge 4 — Self-Reducible `PSPACE` and Collapsing-Oracle Non-Uniformity -/

/-- **Bridge 4 (`bft97_bridge_self_reducible_pspace`):**
Contrasts BFT97's three relativized regimes (`A_eq` where `H1..H6` hold, `A₁` where `H6 ∧ ¬H5`,
and `A_sep` where `¬H1..¬H6`) with the `QBF`-collapsing oracle `bstarQBF` and the non-uniformity
theorem `no_uniform_qbf_collapsing_solver` (`PNP.SelfReduciblePSPACE`). -/
theorem bft97_bridge_self_reducible_pspace :
    PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
    (¬ ∃ e : Nat, ∀ A : Word → Bool, PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) ∧
    (∃ A₁ : Oracle,
      H6Oracle A₁ ∧ ¬ H5Oracle A₁ ∧ ¬ H4Oracle A₁ ∧ ¬ H3Oracle A₁ ∧ ¬ H2Oracle A₁ ∧ ¬ H1Oracle A₁) ∧
    (∃ A_sep : Oracle,
      ¬ H1Oracle A_sep ∧ ¬ H2Oracle A_sep ∧ ¬ H3Oracle A_sep ∧
      ¬ H4Oracle A_sep ∧ ¬ H5Oracle A_sep ∧ ¬ H6Oracle A_sep) :=
  ⟨PNP.SelfReduciblePSPACE.bstarQBF_collapsing,
   PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver,
   bft97_exists_oracle_H6_not_H5,
   bft97_exists_oracle_all_six_fail⟩

/-! ## Section 5: Bridge 5 — Grand Barrier Synthesis and Relativization Landscape -/

/-- **Bridge 5 (`bft97_bridge_grand_barrier_synthesis`):**
Connects the seven-way `¬InP satWord` equivalence and the four-barrier synthesis
(`PNP.GrandBarrierSynthesis`, strictly avoiding legacy class wrappers) with BFT97's relativizing
implication DAG, `H6^A₁ ∧ ¬H5^A₁` separation, tower-sparse bounded-information separation, and
Ogihara's `c < 1` vs `c ≥ 1` pruning threshold. Note: `[Entailment.Consistent Peano]` is isolated
exclusively to this bridge theorem (not `bft97_six_hypotheses_grand_atlas`). -/
theorem bft97_bridge_grand_barrier_synthesis [Entailment.Consistent Peano] :
    ((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
      (¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
      (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1 ∧
      (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
    ((H1 → H2) ∧ (H2 → H3) ∧ (H3 → H4) ∧ (H4 → H5) ∧ (H4 → H6) ∧
     (H1 → H5 ∧ H6) ∧ (H2 → H5 ∧ H6) ∧ (H3 → H5 ∧ H6)) ∧
    (∀ p q C n k : Nat, 1 ≤ q → q ≤ p → 1 ≤ C → 2 ≤ n →
      q * k < p * Nat.log 2 (C * n * 2 ^ k)) := by
  have h7 := PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence
  have h4 := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨h7.1, ⟨h4.1.1.1, h4.1.1.2.1, h4.1.1.2.2.2.2.2.2⟩,
    bft97_six_hypotheses_implication_dag_unrelativized,
    ogihara_c_lt_one_vs_ge_one_boundary.2⟩

/-! ## Section 6: Grand Capstone Atlas -/

/-- **Grand Capstone Atlas (`bft97_six_hypotheses_grand_atlas`):**
Synthesizes every headline result of the Buhrman–Fortnow–Torenvliet (1997) six-hypotheses
formalization in a single assumption-free kernel-checked theorem:
1. Relativizing and unrelativized forward implication DAG (`H1 → H2 → H3 → H4`, `H4 → H5 ∧ H6`);
2. Relativized oracle separation `H6^A₁ ∧ ¬H5^A₁ ∧ … ∧ ¬H1^A₁` via Chevalley–Warning over `𝔽₂`;
3. Collapsing oracle `A_eq` (`H1..H6` all hold) and all-fail oracle `A_sep` (`¬H1..¬H6`);
4. Tower-sparse bounded-information oracle `B` (`L_B ∈ (NP^B \ P^B) ∩ P^B-sel ∩ P^B-mc(2)` with
   explicit polynomial-time 1-query parallel collapse and `¬H1^B`);
5. Quantitative sharpness: Ogihara OR-pruning and `c < 1` vs `c ≥ 1` dichotomy, exact Sauer–Shelah
   Hamming-ball tightness (`sauerBound M k`), weight-guided search sharpness, and kernel-decided
   finite witnesses (`M = 4, k = 2` and `m = 3`);
6. Five live public `PNP` bridges (`FiniteAutomata`, `ComputablePeanoProof`,
   `CKSAPTimeEqPSPACETheorem`, `SelfReduciblePSPACE`, and `GrandBarrierSynthesis`). -/
theorem bft97_six_hypotheses_grand_atlas :
    -- (1) Full relativizing forward implication DAG:
    (∀ A : Oracle,
      (H1Oracle A → H2Oracle A) ∧ (H2Oracle A → H3Oracle A) ∧ (H3Oracle A → H4Oracle A) ∧
      (H4Oracle A → H5Oracle A) ∧ (H4Oracle A → H6Oracle A) ∧
      (H1Oracle A → H5Oracle A ∧ H6Oracle A) ∧ (H2Oracle A → H5Oracle A ∧ H6Oracle A) ∧
      (H3Oracle A → H5Oracle A ∧ H6Oracle A)) ∧
    -- (2) Relativized separation `H6^A₁ ∧ ¬H5^A₁ ∧ … ∧ ¬H1^A₁`:
    (∃ A₁ : Oracle,
      H6Oracle A₁ ∧ ¬ H5Oracle A₁ ∧ ¬ H4Oracle A₁ ∧ ¬ H3Oracle A₁ ∧ ¬ H2Oracle A₁ ∧ ¬ H1Oracle A₁) ∧
    -- (3) Collapsing (`A_eq`) and all-fail (`A_sep`) oracles:
    (∃ A_eq : Oracle,
      H1Oracle A_eq ∧ H2Oracle A_eq ∧ H3Oracle A_eq ∧
      H4Oracle A_eq ∧ H5Oracle A_eq ∧ H6Oracle A_eq) ∧
    (∃ A_sep : Oracle,
      ¬ H1Oracle A_sep ∧ ¬ H2Oracle A_sep ∧ ¬ H3Oracle A_sep ∧
      ¬ H4Oracle A_sep ∧ ¬ H5Oracle A_sep ∧ ¬ H6Oracle A_sep) ∧
    -- (4) Tower-sparse bounded-information separation on `towerLang B`:
    (∃ B : Oracle,
      (∀ q : Word, B q = true → isTowerLen q.length = true) ∧
      InNPOracle B (towerLang B) ∧ ¬ InPOracle B (towerLang B) ∧ ¬ H1Oracle B ∧
      InPSelectiveOracle B (towerLang B) ∧ InPMcConstOracle B 2 (towerLang B)) ∧
    -- (5) Ogihara `c < 1` vs `c ≥ 1` dichotomy, Sauer–Shelah tightness, and `decide` witnesses:
    ((∀ p q C : Nat, 1 ≤ q → p < q → 1 ≤ C →
        ∃ D n0 : Nat, ∀ n : Nat, n0 ≤ n →
          let k := D * (Nat.log 2 n + 1)
          2 ^ k ≤ (2 * n) ^ D ∧ p * Nat.log 2 (C * n * 2 ^ k) < q * k) ∧
      (∀ p q C n k : Nat, 1 ≤ q → q ≤ p → 1 ≤ C → 2 ≤ n →
        q * k < p * Nat.log 2 (C * n * 2 ^ k)) ∧
      (∀ M k : Nat, (sauerEnum M k allTrueExcl).length = sauerBound M k) ∧
      (sauerBound 4 2 = 5 ∧ (sauerEnum 4 2 allTrueExcl).length = 5) ∧
      (replayRange 3 [true, false] = (2, 2))) ∧
    -- (6) Five live public `PNP` library bridges:
    ((∀ (A : Oracle) (words : List Word), InPOracle A (PNP.FiniteAutomata.decideWord words)) ∧
      PrimrecPred (fun p : Nat × Nat => Proof Peano p.1 p.2) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
      ((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
        (¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![]))) := by
  obtain ⟨B, hSp, _, hNP, hNotP, hNotH1, hSel, hMc2, _⟩ :=
    bft97_tower_sparse_oracle_and_bounded_info_separation
  exact ⟨bft97_six_hypotheses_implication_dag,
    bft97_exists_oracle_H6_not_H5,
    bft97_exists_oracle_all_six_hold,
    bft97_exists_oracle_all_six_fail,
    ⟨B, hSp, hNP, hNotP, hNotH1, hSel, hMc2⟩,
    ⟨ogihara_c_lt_one_vs_ge_one_boundary.1,
     ogihara_c_lt_one_vs_ge_one_boundary.2,
     sauer_shelah_tight_hamming_ball,
     ⟨sauer_shelah_M4_k2_witness.1, sauer_shelah_M4_k2_witness.2.1⟩,
     weight_guided_search_m3_witness.1⟩,
    ⟨decideWord_inPOracle,
     PNP.ComputablePeanoProof.primrecPred_proof_peano,
     PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.1,
     PNP.SelfReduciblePSPACE.bstarQBF_collapsing,
     PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1⟩⟩

end PNP.SixHypothesesBFT97Atlas
