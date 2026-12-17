/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Ovens23SwapModelCore
import PNP.PiovezanHT19DLSAModelCore
import PNP.PiovezanHT19InitAndTaskImpossCore
import PNP.PiovezanHT19TaskImpossibilityCore
import PNP.PiovezanHT19ObliviousThreeTwoTheorem
import PNP.PiovezanHT19ObliviousSepTheorem
import PNP.PiovezanHT19FourTwoAndDetObjTheorem
import PNP.PiovezanHT19DetObjTheorem

/-!
# Deterministic Linearizable Set-Agreement Consensus Atlas (OPODIS 2019)

Unified zero-Mathlib entry-point module collecting the full OPODIS 2019 formalization of:
- Felipe de Azevedo Piovezan, Vassos Hadzilacos, and Sam Toueg,
  *"On Deterministic Linearizable Set Agreement Objects"*,
  *23rd International Conference on Principles of Distributed Systems (OPODIS 2019)*,
  LIPIcs Vol. 153, Article No. 16, pp. 16:1–16:15,
  `doi:10.4230/LIPIcs.OPODIS.2019.16`.

## Contents

1. **Parameter Scope and `ObjSpec` Bridge:**
   - `PiovezanHT19ScopeRecord` bundling `(numPorts, agreement, valCard)` hypotheses (`n ≥ 4`,
     `k ≥ 2`, `|V| ≥ n`) with derived arithmetic bounds.
   - `portedSpec_toObjSpec_bridge` and `odSequentialSpec_toObjSpec_det` linking `PortedSpec` to
     `PNP.Ovens23SwapModelCore.ObjSpec`.
2. **Unified Section 3, 4, and 5 Consensus-Power & Separation Theorems:**
   - `piovezanHT19_oblivious_dlsa_atlas` (Section 3: `Theorem 19`, `Corollary 21`, `Theorem 22`).
   - `piovezanHT19_ported_dlsa_atlas` (Section 4: `Theorem 29`, `Corollary 30`, `Theorem 31`).
   - `piovezanHT19_det_obj_atlas` (Section 5: `Theorem 32` for Figure 1 `O_D`).
   - `piovezanHT19_dlsa_consensus_atlas` combining all three sections under `PiovezanHT19ScopeRecord`.
3. **Consolidated Boundary and Negative-Control Suite:**
   - `piovezanHT19_boundary_and_negative_controls` collecting all separation sharpness witnesses,
     impossible/possible task controls, BGA94 input-swap control, 3-port/4-port and `pj ≠ pk`
     separators, `|I| = 2` domain sharpness, `1`-consensus linearizability, and raw sentinel `⊥ = 0`.
-/

set_option autoImplicit false

namespace PNP.PiovezanHT19DLSAConsensusAtlas

open PNP.Ovens23SwapModelCore
open PNP.PiovezanHT19DLSAModelCore
open PNP.PiovezanHT19InitAndTaskImpossCore
open PNP.PiovezanHT19TaskImpossibilityCore
open PNP.PiovezanHT19ObliviousThreeTwoTheorem
open PNP.PiovezanHT19ObliviousSepTheorem
open PNP.PiovezanHT19FourTwoAndDetObjTheorem
open PNP.PiovezanHT19DetObjTheorem

/-! ## Section 1: Parameter Scope and `ObjSpec` Compatibility Bridge -/

/-- Parameter scope record for OPODIS 2019 `(n, k)`-DLSA consensus-power separations and
deterministic non-linearizable `(n, k)`-set-agreement object constructions. -/
structure PiovezanHT19ScopeRecord (numPorts agreement valCard : ℕ) : Prop where
  -- At least `4` ports (`numPorts ≥ 4`), simultaneously satisfying Sections 3, 4, and 5.
  ports_ge_four : 4 ≤ numPorts
  -- Set-agreement parameter `k ≥ 2`, the threshold for non-linearizable `(n, k)`-SA tasks.
  agreement_ge_two : 2 ≤ agreement
  -- Finite proposal domain cardinality `|V| ≥ numPorts`.
  valCard_ge_ports : numPorts ≤ valCard

/-- Derived port bound `3 ≤ numPorts` from `PiovezanHT19ScopeRecord`. -/
theorem PiovezanHT19ScopeRecord.ports_ge_three {n k m : ℕ}
    (h : PiovezanHT19ScopeRecord n k m) : 3 ≤ n :=
  Nat.le_trans (by decide : 3 ≤ 4) h.ports_ge_four

/-- Derived port bound `2 ≤ numPorts` from `PiovezanHT19ScopeRecord`. -/
theorem PiovezanHT19ScopeRecord.ports_ge_two {n k m : ℕ}
    (h : PiovezanHT19ScopeRecord n k m) : 2 ≤ n :=
  Nat.le_trans (by decide : 2 ≤ 3) h.ports_ge_three

/-- Derived port bound `1 ≤ numPorts` from `PiovezanHT19ScopeRecord`. -/
theorem PiovezanHT19ScopeRecord.ports_ge_one {n k m : ℕ}
    (h : PiovezanHT19ScopeRecord n k m) : 1 ≤ n :=
  Nat.le_trans (by decide : 1 ≤ 2) h.ports_ge_two

/-- Derived agreement bound `1 ≤ agreement` from `PiovezanHT19ScopeRecord`. -/
theorem PiovezanHT19ScopeRecord.agreement_ge_one {n k m : ℕ}
    (h : PiovezanHT19ScopeRecord n k m) : 1 ≤ k :=
  Nat.le_trans (by decide : 1 ≤ 2) h.agreement_ge_two

/-- Derived domain cardinality bound `4 ≤ valCard` from `PiovezanHT19ScopeRecord`. -/
theorem PiovezanHT19ScopeRecord.valCard_ge_four {n k m : ℕ}
    (h : PiovezanHT19ScopeRecord n k m) : 4 ≤ m :=
  Nat.le_trans h.ports_ge_four h.valCard_ge_ports

/-- **Sequential `ObjSpec` Bridge (`PNP.Ovens23SwapModelCore.ObjSpec`):**
Every `PortedSpec n V` embeds faithfully into `ObjSpec` via `PortedSpec.toObjSpec` with exact
state domain, initial state, ported operation type `Fin n × V`, response type `V`, and transition
function `O.spec`. -/
theorem portedSpec_toObjSpec_bridge {n : ℕ} {V : Type} (O : PortedSpec n V) :
    O.toObjSpec.Dom = O.Dom ∧
    O.toObjSpec.init = O.init ∧
    O.toObjSpec.Op = (Fin n × V) ∧
    O.toObjSpec.Resp = V ∧
    O.toObjSpec.spec = O.spec :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- On `odSequentialSpec n V`, the embedded `ObjSpec` step function acts as a deterministic
1-consensus object invariant under port identity. -/
theorem odSequentialSpec_toObjSpec_det (n : ℕ) (V : Type) (p₁ p₂ : Fin n) (v : V) :
    (odSequentialSpec n V).toObjSpec.spec none (p₁, v) = (some v, v) ∧
    ∀ v₀ : V, (odSequentialSpec n V).toObjSpec.spec (some v₀) (p₁, v) =
      (odSequentialSpec n V).toObjSpec.spec (some v₀) (p₂, v) :=
  ⟨rfl, fun _ => rfl⟩

/-! ## Section 2: Unified Theorems Across Sections 3, 4, and 5 -/

/-- **Section 3 Oblivious `(3, 2)`-DLSA and `(n, 2)`-DLSA Suite (`Theorem 19`, `Corollary 21`,
`Theorem 22`):**
1. Any oblivious `(3, 2)`-DLSA over a value domain with `3` distinct elements solves 2-consensus.
2. For all `n ≥ 3` and `|V| ≥ n`, any oblivious `(n, 2)`-DLSA `O` solves 2-consensus via a
   `ClientWellFormed` protocol and admits no valid wait-free implementation from one-shot
   `aStarPortedSpec n V` (which is a valid `(n, 2)`-SA task). -/
theorem piovezanHT19_oblivious_dlsa_atlas {n : ℕ} {V : Type}
    [Fintype V] [DecidableEq V] (hn : 3 ≤ n) (hcard : n ≤ Fintype.card V) :
    (∀ (O : DLSASpec 3 2 V), IsOblivious O.toPortedSpec →
      ∀ {a b c : V}, a ≠ b → a ≠ c → b ≠ c →
      CanSolve2Consensus O.toPortedSpec ∧ CanSolve2ConsensusWF O.toPortedSpec) ∧
    (∀ (O : DLSASpec n 2 V), IsOblivious O.toPortedSpec →
      CanSolve2Consensus O.toPortedSpec ∧
      CanSolve2ConsensusWF O.toPortedSpec ∧
      ValidSATaskSpec n 2 V (aStarPortedSpec n V) ∧
      ¬ ∃ Impl : ObjImplFromSATask O.toPortedSpec (aStarPortedSpec n V), ImplValid Impl) := by
  refine ⟨fun O hObliv {a b c} hab hac hbc =>
      theorem19_oblivious_3_2_dlsa_solves_2consensus O hObliv hab hac hbc,
    fun O hObliv => ?_⟩
  have hSol := corollary21_oblivious_n_2_dlsa_solves_2consensus hn hcard O hObliv
  have hSep := theorem22_no_oblivious_dlsa_equiv_n_2_task hn hcard O hObliv
  exact ⟨hSol.1, hSol.2, hSep.1, hSep.2⟩

/-- **Section 4 Ported `(4, 2)`-DLSA and `(n, 2)`-DLSA Suite (`Theorem 29`, `Corollary 30`,
`Theorem 31`):**
1. Any `(4, 2)`-DLSA (without obliviousness) over a domain with `4` distinct values solves
   2-consensus.
2. For all `n ≥ 4` and `|V| ≥ n`, any `(n, 2)`-DLSA `O` solves 2-consensus via a
   `ClientWellFormed` protocol and admits no valid wait-free implementation from one-shot
   `aStarPortedSpec n V` (which is a valid `(n, 2)`-SA task). -/
theorem piovezanHT19_ported_dlsa_atlas {n : ℕ} {V : Type}
    [Fintype V] [DecidableEq V] (hn : 4 ≤ n) (hcard : n ≤ Fintype.card V) :
    (∀ (O : DLSASpec 4 2 V),
      ∀ {a b c d : V}, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      CanSolve2Consensus O.toPortedSpec ∧ CanSolve2ConsensusWF O.toPortedSpec) ∧
    (∀ (O : DLSASpec n 2 V),
      CanSolve2Consensus O.toPortedSpec ∧
      CanSolve2ConsensusWF O.toPortedSpec ∧
      ValidSATaskSpec n 2 V (aStarPortedSpec n V) ∧
      ¬ ∃ Impl : ObjImplFromSATask O.toPortedSpec (aStarPortedSpec n V), ImplValid Impl) := by
  refine ⟨fun O {a b c d} hab hac had hbc hbd hcd =>
      theorem29_dlsa_4_2_solves_2consensus O hab hac had hbc hbd hcd,
    fun O => ?_⟩
  have hSol := corollary30_dlsa_n_2_solves_2consensus hn hcard O
  have hSep := theorem31_no_dlsa_equiv_n_2_task hn hcard O
  exact ⟨hSol.1, hSol.2, hSep.1, hSep.2⟩

/-- **Section 5 Deterministic Non-Linearizable `(n, k)`-SA Object Suite (`Theorem 32`):**
For all `n ≥ 1` and `k ≥ 1`, Figure 1 (`O_D`) maps any valid one-shot `(n, k)`-SA task `A` to a
wait-free concurrent implementation using `A` one-shot (`OneShotSeq`), behaving deterministically as
`odSequentialSpec` sequentially, and satisfying concurrent validity and `k`-agreement; yet for
`n ≥ 2`, `k ≥ 2`, and distinct `a ≠ b : V`, `O_D` over `aStarPortedSpec n V` is NOT Footnote-2
linearizable against `odSequentialSpec n V`. -/
theorem piovezanHT19_det_obj_atlas (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    {V : Type} [DecidableEq V] :
    (∀ (A : PortedSpec n V), ValidSATaskSpec n k V A →
      (∀ C, OdReachable A C →
        (Nonempty (Footnote2LinWitness A [] C.taskHist) ∧
          ∀ W : Footnote2LinWitness A [] C.taskHist, OneShotSeq (W.linSteps.map Prod.snd)) ∧
        ((∀ u ∈ histResps C.objHist, u ∈ histProps C.objHist) ∧
          (∀ r, C.regR = some r → r ∈ histProps C.objHist) ∧
          (histResps C.objHist).toFinset.card ≤ k)) ∧
      (∀ C, OdSeqReachable A C →
        Nonempty (Footnote2LinWitness (odSequentialSpec n V) [] C.objHist)) ∧
      (∀ C, OdReachable A C → ∀ p : Fin n, C.pc p ≠ .idle →
        ∃ C', OdReachable A C' ∧ C'.pc p = .idle)) ∧
    (2 ≤ n → 2 ≤ k → ∀ {a b : V}, a ≠ b →
      ValidSATaskSpec n k V (aStarPortedSpec n V) ∧
      ∃ C : OdConfig n V, OdReachable (aStarPortedSpec n V) C ∧
        ¬ Nonempty (Footnote2LinWitness (odSequentialSpec n V) [] C.objHist)) :=
  theorem32_od_equiv_nk_task_and_non_linearizable n k hn hk

/-- **Master OPODIS 2019 Consensus-Power & Set-Agreement Atlas (`Theorem 19` – `Theorem 32`):**
Under `PiovezanHT19ScopeRecord n k (Fintype.card V)`:
1. Every oblivious `(n, 2)`-DLSA solves 2-consensus and is not equivalent to the `(n, 2)`-SA task;
2. Every general `(n, 2)`-DLSA solves 2-consensus and is not equivalent to the `(n, 2)`-SA task;
3. Figure 1 (`O_D`) implements a deterministic wait-free sequential `1`-consensus / concurrent
   `(n, k)`-SA object from any one-shot `(n, k)`-SA task, yet fails Footnote-2 linearizability on
   `aStarPortedSpec n V` (`k ≥ 2`);
4. Every `PortedSpec` embeds compatibly into `Ovens23SwapModelCore.ObjSpec`. -/
theorem piovezanHT19_dlsa_consensus_atlas {n k : ℕ} {V : Type}
    [Fintype V] [DecidableEq V]
    (hScope : PiovezanHT19ScopeRecord n k (Fintype.card V)) :
    (∀ (O : DLSASpec n 2 V), IsOblivious O.toPortedSpec →
      CanSolve2Consensus O.toPortedSpec ∧
      CanSolve2ConsensusWF O.toPortedSpec ∧
      ¬ ∃ Impl : ObjImplFromSATask O.toPortedSpec (aStarPortedSpec n V), ImplValid Impl) ∧
    (∀ (O : DLSASpec n 2 V),
      CanSolve2Consensus O.toPortedSpec ∧
      CanSolve2ConsensusWF O.toPortedSpec ∧
      ¬ ∃ Impl : ObjImplFromSATask O.toPortedSpec (aStarPortedSpec n V), ImplValid Impl) ∧
    ((∀ (A : PortedSpec n V), ValidSATaskSpec n k V A →
        (∀ C, OdReachable A C →
          (Nonempty (Footnote2LinWitness A [] C.taskHist) ∧
            ∀ W : Footnote2LinWitness A [] C.taskHist, OneShotSeq (W.linSteps.map Prod.snd)) ∧
          ((∀ u ∈ histResps C.objHist, u ∈ histProps C.objHist) ∧
            (∀ r, C.regR = some r → r ∈ histProps C.objHist) ∧
            (histResps C.objHist).toFinset.card ≤ k)) ∧
        (∀ C, OdSeqReachable A C →
          Nonempty (Footnote2LinWitness (odSequentialSpec n V) [] C.objHist)) ∧
        (∀ C, OdReachable A C → ∀ p : Fin n, C.pc p ≠ .idle →
          ∃ C', OdReachable A C' ∧ C'.pc p = .idle)) ∧
      (∀ {a b : V}, a ≠ b →
        ValidSATaskSpec n k V (aStarPortedSpec n V) ∧
        ∃ C : OdConfig n V, OdReachable (aStarPortedSpec n V) C ∧
          ¬ Nonempty (Footnote2LinWitness (odSequentialSpec n V) [] C.objHist))) ∧
    (∀ (O : PortedSpec n V),
      O.toObjSpec.Dom = O.Dom ∧
      O.toObjSpec.init = O.init ∧
      O.toObjSpec.Op = (Fin n × V) ∧
      O.toObjSpec.Resp = V ∧
      O.toObjSpec.spec = O.spec) := by
  have hObliv :=
    (piovezanHT19_oblivious_dlsa_atlas hScope.ports_ge_three hScope.valCard_ge_ports).2
  have hPorted :=
    (piovezanHT19_ported_dlsa_atlas hScope.ports_ge_four hScope.valCard_ge_ports).2
  have hDet :=
    piovezanHT19_det_obj_atlas n k hScope.ports_ge_one hScope.agreement_ge_one (V := V)
  refine ⟨fun O hOb => ?_, fun O => ?_, ?_, fun O => portedSpec_toObjSpec_bridge O⟩
  · obtain ⟨hC, hWF, _, hNo⟩ := hObliv O hOb
    exact ⟨hC, hWF, hNo⟩
  · obtain ⟨hC, hWF, _, hNo⟩ := hPorted O
    exact ⟨hC, hWF, hNo⟩
  · refine ⟨hDet.1, fun {a b} hab => hDet.2 hScope.ports_ge_two hScope.agreement_ge_two hab⟩

/-! ## Section 3: Consolidated Boundary and Negative-Control Suite -/

/-- **Consolidated Boundary and Negative-Control Suite (OPODIS 2019):**
Collects every verified sharpness, necessity, and counterexample control across Sections 2–6:
1. `LastStepPortInvariant` is strictly weaker than `IsOblivious` (`portHistoryDependentSpec`);
2. Omitting the BGA94 input swap (`bga94NoSwapProto`) breaks 2-consensus agreement even from `[]`;
3. No one-shot `(n, k)`-SA task with registers solves 2-consensus for `k ≥ 2`, whereas multi-shot
   `aStarPortedSpec n V` solves 2-consensus for `n ≥ 3`;
4. Self-notice pairs exist in `aStarPortedSpec`, and over `|V| = 2` (`Bool`), `idDLSASpec n` and
   `idDLSASpec 4` cannot solve 2-consensus via any `ClientWellFormed` protocol;
5. Over `3` ports, `threePortNonGoodDLSA (Fin 3)` is a valid `(3, 2)`-DLSA that is NOT good,
   realizes `Claim 29.1`'s 3-cycle, and breaks `Lemma 28` when `pj = pk = 2`;
6. Instantiating `O_D` with deterministic 1-consensus (`odSequentialSpec`) IS Footnote-2
   linearizable in all executions, whereas using a raw sentinel `⊥ = 0 : Fin 2` violates
   `OneShotSeq` on the underlying task. -/
theorem piovezanHT19_boundary_and_negative_controls :
    (∃ O : PortedSpec 4 (Fin 4), LastStepPortInvariant O ∧ ¬ IsOblivious O) ∧
    (bgaNoSwapInnerProto.Solves2Consensus bgaNoSwapConsensusObj [] ∧
      ¬ (bga94NoSwapProto [] bgaNoSwapInnerProto).Solves2Consensus bgaNoSwapConsensusObj []) ∧
    (∀ (n k : ℕ) (TaskCopy V RegIdx RegVal : Type)
        [DecidableEq TaskCopy] [DecidableEq RegIdx] [DecidableEq V],
        1 ≤ n → 2 ≤ k → ∀ {a b : V}, a ≠ b →
        ∀ (P : TwoProcSATaskProto n TaskCopy V RegIdx RegVal),
          P.OneShotDisciplined (aStarPortedSpec n V) →
          ValidSATaskSpec n k V (aStarPortedSpec n V) ∧
            ¬ P.Solves2Consensus (aStarPortedSpec n V)) ∧
    (∀ (n : ℕ), 3 ≤ n → ∀ (V : Type) [DecidableEq V] (a b : V),
        a ≠ b → CanSolve2Consensus (aStarPortedSpec n V)) ∧
    (∀ (n : ℕ) (hn : 2 ≤ n) (V : Type) (a b : V), a ≠ b →
        let p0 : Fin n := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩
        let S : SeqExec n V := [(p0, a, a)]
        validSeq (aStarPortedSpec n V) S ∧
          NoticesOblivAfter (aStarPortedSpec n V) S b b ∧
          IsGoodObliv (aStarPortedSpec n V)) ∧
    (∀ (n : ℕ) (hn : 1 ≤ n),
      IsOblivious (idDLSASpec n hn).toPortedSpec ∧
        ¬ CanSolve2ConsensusWF (idDLSASpec n hn).toPortedSpec) ∧
    ((idDLSASpec 4 (by decide)).hn = (by decide : 1 ≤ 4) ∧
      (idDLSASpec 4 (by decide)).hk = (by decide : 1 ≤ 2) ∧
      ¬ CanSolve2ConsensusWF (idDLSASpec 4 (by decide)).toPortedSpec) ∧
    (¬ IsGoodPorted (threePortNonGoodDLSA (Fin 3)).toPortedSpec ∧
      (¬ NoticesPorted (threePortNonGoodDLSA (Fin 3)).toPortedSpec 2 1 0 0 ∧
        NoticesPorted (threePortNonGoodDLSA (Fin 3)).toPortedSpec 1 2 0 0 ∧
        ¬ NoticesPorted (threePortNonGoodDLSA (Fin 3)).toPortedSpec 0 0 1 2 ∧
        NoticesPorted (threePortNonGoodDLSA (Fin 3)).toPortedSpec 2 1 1 2 ∧
        ¬ NoticesPorted (threePortNonGoodDLSA (Fin 3)).toPortedSpec 1 2 2 1 ∧
        NoticesPorted (threePortNonGoodDLSA (Fin 3)).toPortedSpec 0 0 2 1) ∧
      (¬ NoticesPorted (threePortNonGoodDLSA (Fin 3)).toPortedSpec 2 1 0 0 ∧
        ¬ NoticesPorted (threePortNonGoodDLSA (Fin 3)).toPortedSpec 2 2 0 0)) ∧
    (∀ (n : ℕ) (V : Type) (C : OdConfig n V),
      OdReachable (odSequentialSpec n V) C →
      Nonempty (Footnote2LinWitness (odSequentialSpec n V) [] C.objHist)) ∧
    (let S0 := OdRawSentinelConfig.init 2
      let S1 := S0.apply (.invoke 0 0)
      let S2 := S1.apply (.internal 0 none)
      let S3 := S2.apply (.internal 0 none)
      let S4 := S3.apply (.internal 0 (some 0))
      let S5 := S4.apply (.internal 0 none)
      let S6 := S5.apply (.finish 0)
      let S7 := S6.apply (.invoke 0 1)
      let S8 := S7.apply (.internal 0 none)
      let S9 := S8.apply (.internal 0 none)
      S9.taskHist = [.inv 0 0 0, .resp 0 0 0, .inv 1 0 1] ∧
      ¬ OneShotSeq ((histInvs S9.taskHist).map (fun x => (x.2.1, x.2.2, x.2.2)))) := by
  refine ⟨⟨portHistoryDependentSpec.toPortedSpec, lastStepPortInvariant_not_isOblivious⟩,
    bga94_noSwap_counterexample,
    fun _ _ _ _ _ _ _ _ _ hn hk _ _ hab P hOS => saTask_2consensus_impossible hn hk hab P hOS,
    fun n hn _ _ a b hab => aStar_multishot_solves_2consensus n hn hab,
    fun _ hn _ _ _ hab => aStar_self_notice_witness hn hab,
    fun n hn => idDLSASpec_no_2consensus n hn,
    four_two_two_val_no_2consensus,
    threePortNonGood_pj_eq_pk_and_3port_control,
    fun _ _ _ hC => odImpl_consensus_linearizable hC,
    odRawSentinel_broken_negative_control⟩

end PNP.PiovezanHT19DLSAConsensusAtlas
