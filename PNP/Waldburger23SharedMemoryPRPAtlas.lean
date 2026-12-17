/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Waldburger23SharedMemoryCore
import PNP.Waldburger23RoundlessCoverAndNPCore
import PNP.Waldburger23RoundlessDichotomyTheorem
import PNP.Waldburger23RoundBasedFootprintCore
import PNP.Waldburger23RoundBasedQBFCore
import PNP.Waldburger23RoundBasedPSPACETheorem

/-!
# Shared-Memory Presence Reachability Dichotomy & PSPACE-Completeness Atlas (`Waldburger23`)

Unified zero-Mathlib atlas tying together all six core and theorem modules of the
`Waldburger23` shared-memory presence reachability (`PRP`) formalization:
- `PNP.Waldburger23SharedMemoryCore`: roundless and round-based concrete/abstract semantics,
  copycat monotonicity, `Proposition 7`, `Proposition 16`, and normal-form step/round bounds
  (`≤ 4 |Q| + dim` and `≤ |Q| (2v + 5) + dim`) with `+ dim` sharpness witnesses;
- `PNP.Waldburger23RoundlessCoverAndNPCore` & `PNP.Waldburger23RoundlessDichotomyTheorem`:
  roundless `NP`-completeness (`3-SAT -> COVER`, `dim = 1` uninitialized `PRP`, polynomial
  certificates), fixed-`dim` and uninitialized `P` algorithms, `CVP` `P`-completeness,
  `Algorithm 2` (`Lemma A.3`, `Lemma A.4`, and three concrete bug witnesses), and `3-SAT -> TARGET`
  (`Proposition 13`);
- `PNP.Waldburger23RoundBasedFootprintCore`, `PNP.Waldburger23RoundBasedQBFCore`, &
  `PNP.Waldburger23RoundBasedPSPACETheorem`: window gluing (`Lemma B.6` + `w=0, v=0` refutation,
  `Lemma B.5`, `Lemma 21`), `Algorithm 1` (`Lemma B.8`, `Proposition 22` + `accept`-`inc`-at-`K`
  counterexample), repaired polynomial bit-space bound (`Lemma B.12` + `Θ(v^4)` refutation,
  `Proposition 23`), pigeonhole stopping, `BMSW22` merging and `Lemma 25`, repaired `Figure 7`
  `pQBF` `PSPACE`-hardness (`Proposition 19` + literal `Figure 7b` refutation), and `Theorem 20`.
-/

set_option autoImplicit false

namespace PNP.Waldburger23SharedMemoryPRPAtlas

open PNP.Waldburger23SharedMemoryCore
open PNP.Waldburger23RoundlessCoverAndNPCore
open PNP.Waldburger23RoundlessDichotomyTheorem
open PNP.Waldburger23RoundBasedFootprintCore
open PNP.Waldburger23RoundBasedQBFCore
open PNP.Waldburger23RoundBasedPSPACETheorem
open PNP.GayMP24CAMPBroadcastCore

/-! ## Section 1: Executable `3-QBF` Sanity Witnesses -/

section ExecutableWitnesses

/-- Valid `1`-pair `3-QBF` witness `∀ x_1 ∃ x_0, (x_0 ∨ x_1) ∧ (¬x_0 ∨ ¬x_1)`. -/
def qbf3ValidWitness : QBF3 :=
  let x0 : QBFLit 2 := ⟨⟨0, by decide⟩, true⟩
  let nx0 : QBFLit 2 := ⟨⟨0, by decide⟩, false⟩
  let x1 : QBFLit 2 := ⟨⟨1, by decide⟩, true⟩
  let nx1 : QBFLit 2 := ⟨⟨1, by decide⟩, false⟩
  ⟨1, [⟨x0, x1, x1⟩, ⟨nx0, nx1, nx1⟩]⟩

/-- Invalid `1`-pair `3-QBF` witness `∀ x_1 ∃ x_0, (x_0 ∨ x_1) ∧ (¬x_0 ∨ x_1)`. -/
def qbf3InvalidWitness : QBF3 :=
  let x0 : QBFLit 2 := ⟨⟨0, by decide⟩, true⟩
  let nx0 : QBFLit 2 := ⟨⟨0, by decide⟩, false⟩
  let x1 : QBFLit 2 := ⟨⟨1, by decide⟩, true⟩
  ⟨1, [⟨x0, x1, x1⟩, ⟨nx0, x1, x1⟩]⟩

/-- Kernel evaluation verifies `evalQBF3 qbf3ValidWitness = true`. -/
theorem qbf3_valid_witness_spec : evalQBF3 qbf3ValidWitness = true := by decide

/-- Kernel evaluation verifies `evalQBF3 qbf3InvalidWitness = false`. -/
theorem qbf3_invalid_witness_spec : evalQBF3 qbf3InvalidWitness = false := by decide

/-- The error state of `pQBF qbf3ValidWitness` is coverable in the uninitialized `v = 0` protocol. -/
theorem qbf3_valid_witness_covered :
    RBCover (pQBF qbf3ValidWitness) (pQBF_qerr qbf3ValidWitness) :=
  (pQBF_cover_iff qbf3ValidWitness).2 qbf3_valid_witness_spec

/-- The error state of `pQBF qbf3InvalidWitness` is unreachable in `pQBF qbf3InvalidWitness`. -/
theorem qbf3_invalid_witness_uncovered :
    ¬ RBCover (pQBF qbf3InvalidWitness) (pQBF_qerr qbf3InvalidWitness) := by
  intro h
  have ht := (pQBF_cover_iff qbf3InvalidWitness).1 h
  rw [qbf3_invalid_witness_spec] at ht
  cases ht

end ExecutableWitnesses

/-! ## Section 2: Packaged Domain Suites -/

section Suites

/-- Core shared-memory operational semantics, copycat correspondence, and normal-form suite. -/
structure SharedMemoryCoreSuite : Prop where
  -- Roundless copycat monotonicity (concrete monotonic increment closure).
  rlCopycat : ∀ {P : RLProtocol} {γ₁ γ₂ : RLConcreteCfg P.numStates P.dim P.numData} {π}
    (_hrun : RLConcreteExec P γ₁ π γ₂) {q₂ : Fin P.numStates}, 0 < γ₂.st q₂ →
    ∃ q₁ : Fin P.numStates, 0 < γ₁.st q₁ ∧
      ∃ π', RLConcreteExec P ⟨msAdd γ₁.st q₁, γ₁.data⟩ π' ⟨msAdd γ₂.st q₂, γ₂.data⟩
  -- Roundless concrete-vs-abstract reachability equivalence (`Proposition 7`).
  rlProp7 : ∀ (P : RLProtocol) (S : Fin P.numStates → Bool) (d : Fin P.dim → Fin P.numData),
    (∃ γ₀ π γ, RLConcreteInit P γ₀ ∧ RLConcreteExec P γ₀ π γ ∧
        (∀ q, decide (0 < γ.st q) = S q) ∧ γ.data = d) ↔
    (∃ σ₀ ρ σ, RLAbstractInit P σ₀ ∧ RLAbstractExec P σ₀ ρ σ ∧ σ.st = S ∧ σ.data = d)
  -- Roundless presence formula equivalence across concrete and abstract executions.
  rlFormulaEquiv : ∀ (P : RLProtocol) (φ : RLPresenceFormula P.numStates P.dim P.numData),
    (∃ γ₀ π γ, RLConcreteInit P γ₀ ∧ RLConcreteExec P γ₀ π γ ∧ evalRLFormulaConcrete γ φ = true) ↔
    (∃ σ₀ ρ σ, RLAbstractInit P σ₀ ∧ RLAbstractExec P σ₀ ρ σ ∧ evalRLFormula σ φ = true)
  -- Roundless normal-form step bound `≤ 4 |Q| + dim`.
  rlNormalForm : ∀ {P : RLProtocol} {σ₀ σf : RLAbstractCfg P.numStates P.dim P.numData} {ρ},
    RLAbstractExec P σ₀ ρ σf →
    ∃ ρ', RLAbstractExec P σ₀ ρ' σf ∧ ρ'.length ≤ 4 * P.numStates + P.dim
  -- Tightness witness proving the `+ dim` term cannot be dropped from roundless normal forms.
  rlNormalFormDimSharp :
    let P := rlDimWitnessProtocol 10
    let σf : RLAbstractCfg P.numStates P.dim P.numData :=
      ⟨fun _ => true, fun _ => ⟨1, by simp [P, rlDimWitnessProtocol]⟩⟩
    (∃ σ₀ ρ, RLAbstractInit P σ₀ ∧ RLAbstractExec P σ₀ ρ σf) ∧
    (∀ σ₀ ρ, RLAbstractInit P σ₀ → RLAbstractExec P σ₀ ρ σf → 4 * P.numStates < ρ.length)
  -- Round-based copycat monotonicity across `(q, k)` locations.
  rbCopycat : ∀ {P : RBProtocol} {γ₁ γ₂ : RBConcreteCfg P.numStates P.dim P.numData} {π}
    (_hrun : RBConcreteExec P γ₁ π γ₂) {loc₂ : RBLoc P.numStates}, 0 < γ₂.st loc₂ →
    ∃ loc₁ : RBLoc P.numStates, 0 < γ₁.st loc₁ ∧
      ∃ π', RBConcreteExec P ⟨msAdd γ₁.st loc₁, γ₁.data⟩ π' ⟨msAdd γ₂.st loc₂, γ₂.data⟩
  -- Round-based concrete-vs-abstract equivalence (`Proposition 16`).
  rbProp16 : ∀ (P : RBProtocol) (L : RBLoc P.numStates → Bool) (d : RBReg P.dim → Fin P.numData),
    (∃ γ₀ π γ, RBConcreteInit P γ₀ ∧ RBConcreteExec P γ₀ π γ ∧
        (∀ loc, decide (0 < γ.st loc) = L loc) ∧ γ.data = d) ↔
    (∃ σ₀ ρ σ, RBAbstractInit P σ₀ ∧ RBAbstractExec P σ₀ ρ σ ∧ σ.st = L ∧ σ.data = d)
  -- Round-based normal-form per-round step bound `≤ |Q| (2v + 5) + dim`.
  rbNormalForm : ∀ {P : RBProtocol} {σ₀ σf : RBAbstractCfg P.numStates P.dim P.numData} {ρ},
    RBAbstractExec P σ₀ ρ σf →
    ∃ ρ', RBAbstractExec P σ₀ ρ' σf ∧
      ∀ k : Nat, rbRoundStepCount ρ' k ≤ P.numStates * (2 * P.v + 5) + P.dim
  -- Tightness witness proving `+ dim` cannot be omitted in round-based normal forms (`Lemma B.11`).
  rbNormalFormDimSharp :
    let P := rbDimWitnessProtocol 10
    let σf : RBAbstractCfg P.numStates P.dim P.numData :=
      ⟨fun loc => decide (loc.2 = 0),
        fun reg => if reg.1 = 0 then ⟨1, by simp [P, rbDimWitnessProtocol]⟩ else P.d0⟩
    (∃ σ₀ ρ, RBAbstractInit P σ₀ ∧ RBAbstractExec P σ₀ ρ σf) ∧
    (∀ σ₀ ρ, RBAbstractInit P σ₀ → RBAbstractExec P σ₀ ρ σf →
      P.numStates * (2 * P.v + 5) < rbRoundStepCount ρ 0)

/-- Roundless `COVER`, `TARGET`, `PRP` `P` vs `NP`-completeness dichotomy, and `Algorithm 2` suite. -/
structure RoundlessDichotomySuite : Prop where
  -- Abstract `RLCover` equals concrete `COVER`.
  coverIffConcrete : ∀ (P : RLProtocol) (qf : Fin P.numStates),
    RLCover P qf ↔ ∃ γ₀ π γ, RLConcreteInit P γ₀ ∧ RLConcreteExec P γ₀ π γ ∧ 0 < γ.st qf
  -- `TARGET` reduces directly to singleton-clause `RLDNFPRP`.
  targetIffDnf : ∀ (P : RLProtocol) (qf : Fin P.numStates),
    RLTarget P qf ↔ RLDNFPRP P [rlTargetClause P qf]
  -- `COVER` reduces to `TARGET` for `0 < dim` via joker state.
  coverToTarget : ∀ (P : RLProtocol) (hdim : 0 < P.dim) (qf : Fin P.numStates),
    RLCover P qf ↔ RLTarget (coverToTarget P hdim qf) qf
  -- Roundless `PRP` lies in `NP` via polynomial-length certificates (`≤ 4 |Q| + dim`).
  prpInNP : ∀ (P : RLProtocol) (φ : RLPresenceFormula P.numStates P.dim P.numData),
    RLPRP P φ ↔
    ∃ c : RLCert P, c.steps.length ≤ 4 * P.numStates + P.dim ∧ checkRLCert P φ c = true
  -- Initialized `COVER` is `NP`-hard (`3-SAT -> COVER`, `Proposition 8`).
  satToCover : ∀ (n : Nat) (φ : ThreeCNF n),
    ThreeSAT n φ ↔ RLCover (pSAT_cover n φ) (pSAT_cover_qf n φ)
  -- Uninitialized `dim = 1` general `PRP` is `NP`-hard (`Proposition 9`).
  uninitDim1PrpSat : ∀ (n : Nat) (φ : ThreeCNF n),
    ThreeSAT n φ ↔ RLPRP (pPRP_uninit n) (cnfToRLFormula φ)
  -- Uninitialized `COVER` is in `P` via simultaneous fixed-point saturation (`Proposition 11(a)`).
  uninitCoverInP : ∀ (P : RLProtocol), P.Uninitialized → ∀ qf : Fin P.numStates,
    RLCover P qf ↔ uninitCoverSat P qf = true
  -- Fixed-`dim` `COVER` is decidable in fixed-`dim` polynomial time via FWO phases (`Proposition 11(b)`).
  fixedDimCover : ∀ (P : RLProtocol), P.WellFormed → ∀ qf : Fin P.numStates,
    RLCover P qf ↔ fixedDimCoverSat P qf
  -- Same-FWO merging for well-formed roundless executions (`BMSW22 Lemmas 16–17`).
  mergeSameFwo : ∀ (P : RLProtocol), P.WellFormed →
    ∀ {σ₀₁ σ₀₂ σ₁ σ₂ : RLAbstractCfg P.numStates P.dim P.numData} {ρ₁ ρ₂},
    RLAbstractInit P σ₀₁ → RLAbstractInit P σ₀₂ →
    RLAbstractExec P σ₀₁ ρ₁ σ₁ → RLAbstractExec P σ₀₂ ρ₂ σ₂ →
    rlFWO ρ₁ = rlFWO ρ₂ →
    ∃ σ₀ ρ σ, RLAbstractInit P σ₀ ∧ RLAbstractExec P σ₀ ρ σ ∧
      (∀ q, σ₁.st q = true ∨ σ₂.st q = true → σ.st q = true)
  -- Uninitialized `dim = 1` `COVER` is `P`-hard (`CVP -> COVER`, `Proposition 11(c)`).
  cvpToCover : ∀ (C : BoolCircuit) (out : Fin C.numGates) (want : Bool),
    RLCover (pCVP C out want) (pCVP_qf C out want) ↔ evalCircuit C out = want
  -- Uninitialized reduction for `dim = 1` `PRP` (`Lemma A.3`).
  lemmaA3 : ∀ (P : RLProtocol), P.dim = 1 → P.WellFormed →
    ∀ φ : RLPresenceFormula P.numStates P.dim P.numData,
    RLPRP P φ ↔ RLPRP (toUninitDim1 P) φ
  -- `dim = 1` uninitialized non-empty execution recovery (`Lemma A.4`).
  lemmaA4 : ∀ (P : RLProtocol), P.dim = 1 → P.Uninitialized →
    ∀ {σ₀ σf : RLAbstractCfg P.numStates P.dim P.numData} {ρ},
    RLAbstractInit P σ₀ → RLAbstractExec P σ₀ ρ σf → ρ ≠ [] →
    ∃ S : Fin P.numStates → Bool,
      RLAbstractExec P σ₀ (sysNonDesert ρ) ⟨S, σf.data⟩ ∧
      (∀ q, σ₀.st q = true → S q = true) ∧
      (∀ i : Fin ρ.length, S (ρ[i]).1.dst = true) ∧
      (∀ d_any : Fin P.dim → Fin P.numData, RLAbstractExec P ⟨S, d_any⟩ ρ σf)
  -- Repaired polynomial-time `Algorithm 2` exactness for uninitialized `dim = 1` `DNF-PRP` (`Theorem 12`).
  alg2Exact : ∀ (P : RLProtocol) (hdim : P.dim = 1), P.WellFormed → P.Uninitialized →
    ∀ ψ : RLDNF P.numStates P.dim P.numData,
    RLDNFPRP P ψ ↔ alg2DNFPRP P hdim ψ = true
  -- `3-SAT ->` uninitialized `TARGET` (`Proposition 13`).
  satToTarget : ∀ (n : Nat) (φ : ThreeCNF n),
    ThreeSAT n φ ↔ RLTarget (pSAT_target n φ) (pSAT_target_qf n φ)
  -- Concrete refutation of the zero-step omission defect in `Algorithm 2`.
  alg2Bug1ZeroStep :
    let P : RLProtocol := ⟨1, 1, 2, ⟨0, by omega⟩, fun _ => true, []⟩
    let ψ : RLDNF 1 1 2 :=
      [[⟨.populated ⟨0, by omega⟩, true⟩, ⟨.contains ⟨0, by omega⟩ ⟨0, by omega⟩, true⟩]]
    RLDNFPRP P ψ ∧ alg2DNFPRP P rfl ψ = true ∧ alg2_buggyNoZero P rfl ψ = false
  -- Concrete refutation of the missing clause-consistency defect in `Algorithm 2`.
  alg2Bug2Contradiction :
    let q0 : Fin 2 := ⟨0, by omega⟩; let q1 : Fin 2 := ⟨1, by omega⟩
    let d0 : Fin 2 := ⟨0, by omega⟩; let d1 : Fin 2 := ⟨1, by omega⟩
    let r0 : Fin 1 := ⟨0, by omega⟩
    let P : RLProtocol := ⟨2, 1, 2, d0, fun q => decide (q = q0),
      [⟨q0, .write r0 d1, q1⟩, ⟨q1, .write r0 d1, q1⟩]⟩
    let ψ : RLDNF 2 1 2 := [[⟨.populated q0, true⟩, ⟨.populated q0, false⟩]]
    ¬ RLDNFPRP P ψ ∧ alg2DNFPRP P rfl ψ = false ∧ alg2_buggyNoDisj P rfl ψ = true
  -- Concrete refutation of the single-writer restriction defect in `Algorithm 2`.
  alg2Bug3TwoWriter :
    let q0 : Fin 3 := ⟨0, by omega⟩; let q1 : Fin 3 := ⟨1, by omega⟩; let q2 : Fin 3 := ⟨2, by omega⟩
    let d0 : Fin 2 := ⟨0, by omega⟩; let d1 : Fin 2 := ⟨1, by omega⟩; let r0 : Fin 1 := ⟨0, by omega⟩
    let P : RLProtocol := ⟨3, 1, 2, d0, fun q => decide (q = q0),
      [⟨q2, .write r0 d1, q1⟩, ⟨q0, .write r0 d1, q1⟩]⟩
    let ψ : RLDNF 3 1 2 := [[⟨.populated q0, false⟩, ⟨.populated q2, false⟩]]
    RLDNFPRP P ψ ∧ alg2DNFPRP P rfl ψ = true ∧ alg2_buggySingleWriter P rfl ψ = false

/-- Round-based sliding-window gluing, `Algorithm 1`, repaired bit-space, `3-QBF`, and `Theorem 20` suite. -/
structure RoundBasedPSPACESuite : Prop where
  -- Overlapping footprint gluing with width `max P.v 1` (`Lemma B.6`).
  lemmaB6 : ∀ {P : RBProtocol} {lo hi : Int},
    lo + (max P.v 1 : Int) ≤ hi →
    ∀ (τm : RBFootprint P lo hi) (τp : RBFootprint P (lo + 1) (hi + 1)),
    projectFootprint (lo + 1) hi (by omega) (Int.le_refl hi) τm =
      projectFootprint (lo + 1) hi (Int.le_refl (lo + 1)) (by omega) τp →
    ∃ T : RBFootprint P lo (hi + 1),
      projectFootprint lo hi (Int.le_refl lo) (by omega) T = τm ∧
      projectFootprint (lo + 1) (hi + 1) (by omega) (Int.le_refl (hi + 1)) T = τp
  -- Concrete `w = 0, v = 0` counterexample showing why `effVis = max P.v 1` is necessary in `Lemma B.6`.
  lemmaB6Counterexample :
    let P := lemmaB6CounterProto
    ∃ (τm : RBFootprint P 0 0) (τp : RBFootprint P 1 1),
      projectFootprint 1 0 (by omega) (by omega) τm =
        projectFootprint 1 0 (by omega) (by omega) τp ∧
      ¬ ∃ T : RBFootprint P 0 1,
          projectFootprint 0 0 (by omega) (by omega) T = τm ∧
          projectFootprint 1 1 (by omega) (by omega) T = τp
  -- Inductive global execution gluing over window sequences (`Lemma 21`).
  lemma21 : ∀ {P : RBProtocol} {K : Nat}
    (τ : (k : Nat) → k ≤ K → RBFootprint P ((k : Int) - (effVis P - 1 : Nat)) (k : Int))
    (T : (k : Nat) → k < K → RBFootprint P ((k : Int) - (effVis P - 1 : Nat)) ((k : Int) + 1)),
    (∀ k (hk : k < K),
      projectFootprint ((k : Int) - (effVis P - 1 : Nat)) (k : Int) (Int.le_refl _) (by omega) (T k hk) =
        τ k (by omega)) →
    (∀ k (hk : k < K),
      projectFootprint (((k + 1 : Nat) : Int) - (effVis P - 1 : Nat)) ((k + 1 : Nat) : Int)
        (by omega) (by omega) (T k hk) = τ (k + 1) (by omega)) →
    ∃ (σ₀ : RBAbstractCfg P.numStates P.dim P.numData)
      (ρ : List (RegMove (RBLoc P.numStates) (RBReg P.dim) (Fin P.numData) × Bool))
      (hv : sysExecValid (rbAllowed P) σ₀ ρ),
      IsLocalCfg P (-((effVis P - 1 : Nat) : Int)) (K : Int) σ₀ ∧
      (∀ e ∈ ρ, e.1.src.2 ≤ K) ∧
      ∀ k (hk : k ≤ K),
        execFootprint P ((k : Int) - (effVis P - 1 : Nat)) (k : Int) hv = τ k hk
  -- Concrete refutation of the missing `accept` `inc`-at-`K` check in `Algorithm 1`.
  alg1IncAtKCounterexample :
    let P := incAtKCounterProto
    let q0 : Fin P.numStates := ⟨0, by simp [P, incAtKCounterProto]⟩
    let q1 : Fin P.numStates := ⟨1, by simp [P, incAtKCounterProto]⟩
    let ψ : RBFormula P.numStates P.dim P.numData :=
      .conj (.apc (.closed (.neg (.atom (.populated q0 (.const 0))))))
            (.apc (.forallK (.neg (.atom (.populated q1 (.varPlus 0))))))
    ¬ RBPRP P ψ ∧
    ∃ T0 : RBFootprint P (-1) 0,
      T0.initCfg = restrictCfg P (-1) 0 (mkRBInitCfg P P.initState) ∧
      T0.finalCfg.st (q0, 0) = false ∧ T0.finalCfg.st (q1, 0) = false ∧
      evalBlankProp P (.neg (.atom (.populated q1 (.varPlus 0)))) = true
  -- Concrete refutation of the paper's `Θ(v^2)` space bound (`Lemma B.12` repaired to `Θ(v^4)`).
  lemmaB12Refutation :
    (∀ C : Nat, ∃ dim : Nat,
      let P := rbSpaceRefuteProto 1 dim
      C * paperLemmaB12Bound P.numStates P.numData P.dim P.v <
        footprintBitsMoveList P (P.v + 1) 0 ∧
      C * paperLemmaB12Bound P.numStates P.numData P.dim P.v <
        footprintBitsCfgList P (P.v + 1) 0) ∧
    (∀ C : Nat, ∃ v : Nat,
      let P := rbSpaceRefuteProto v 1
      C * paperLemmaB12Bound P.numStates P.numData P.dim P.v <
        footprintBitsCfgList P (P.v + 1) ((P.v + 1) * (P.numStates * (2 * P.v + 5) + P.dim)))
  -- Uninitialized round-based execution merging (`BMSW22 Prop 10`).
  uninitMerge : ∀ {P : RBProtocol}, P.Uninitialized →
    ∀ {σ₀₁ σ₁ σ₀₂ σ₂ : RBAbstractCfg P.numStates P.dim P.numData} {ρ₁ ρ₂},
    RBAbstractInit P σ₀₁ → RBAbstractExec P σ₀₁ ρ₁ σ₁ →
    RBAbstractInit P σ₀₂ → RBAbstractExec P σ₀₂ ρ₂ σ₂ →
    ∃ σ₀ ρ σ, RBAbstractInit P σ₀ ∧ RBAbstractExec P σ₀ ρ σ ∧
      (∀ loc, σ₁.st loc = true ∨ σ₂.st loc = true → σ.st loc = true)
  -- `3-QBF` quantifier-prefix next-valuation enumeration exactness (`BMSW22 Lemma 25`).
  lemma25 : ∀ (φ : QBF3),
    let ν₀ : Fin (2 * φ.m) → Bool := fun _ => false
    (∃ t < 2 ^ (2 * φ.m),
      (∀ r < t, qbfNextMsgs φ (Nat.repeat (qbfNext φ) r ν₀) (2 * φ.m) = .wait) ∧
      qbfNextMsgs φ (Nat.repeat (qbfNext φ) t ν₀) (2 * φ.m) =
        if evalQBF3 φ then .yes else .no) ∧
    ((∃ k : Nat, qbfNextMsgs φ (Nat.repeat (qbfNext φ) k ν₀) (2 * φ.m) = .yes) ↔
      evalQBF3 φ = true) ∧
    ((∃ k : Nat, qbfNextMsgs φ (Nat.repeat (qbfNext φ) k ν₀) (2 * φ.m) = .no) ↔
      evalQBF3 φ = false)
  -- Clause checker correctness (`BMSW22 Lemma 24`).
  lemma24 : ∀ (φ : QBF3) (k : Nat) (ν : Fin (2 * φ.m) → Bool),
    RBCoverLoc (pQBF φ) (pQBF_qpsi φ, k) →
    (∀ i : Fin (2 * φ.m), ∀ val : Bool,
      RBCanWrite (pQBF φ) k (pQBF_reg0 φ) (pQBF_litSym φ i val) ↔ ν i = val) →
    (RBCoverLoc (pQBF φ) (pQBF_qyes φ, k) ↔ evalQBFMatrix φ ν = true) ∧
    (RBCoverLoc (pQBF φ) (pQBF_qno φ, k) ↔ evalQBFMatrix φ ν = false)
  -- Round-by-round gadget and message symbol invariant (`BMSW22 Lemma 27`).
  lemma27 : ∀ (φ : QBF3) (k : Nat),
    let ν := Nat.repeat (qbfNext φ) k (fun _ => false)
    (∀ i : Fin (2 * φ.m), ∀ val : Bool,
      RBCoverLoc (pQBF φ) (pQBF_gStart φ i val, k) ↔ ν i = val) ∧
    (∀ i : Fin (2 * φ.m), ∀ val : Bool,
      RBCanWrite (pQBF φ) k (pQBF_reg0 φ) (pQBF_litSym φ i val) ↔ ν i = val) ∧
    RBCoverLoc (pQBF φ) (pQBF_qpsi φ, k) ∧
    RBCoverLoc (pQBF φ) (pQBF_qint φ, k) ∧
    (0 < k → ∀ j : Fin (2 * φ.m + 1), ∀ msg : ValMsg,
      RBCanWrite (pQBF φ) k (pQBF_reg0 φ) (pQBF_msgSym φ j msg) ↔
        qbfNextMsgs φ (Nat.repeat (qbfNext φ) (k - 1) (fun _ => false)) j.val = msg)
  -- Repaired uninitialized `3-QBF -> COVER` hardness (`Proposition 19` / `BMSW22 Theorem 23`).
  qbfCover : ∀ φ : QBF3, RBCover (pQBF φ) (pQBF_qerr φ) ↔ evalQBF3 φ = true
  -- Concrete refutation of the literal inverted universal gadget in `BMSW22 Figure 7b`.
  fig7bBugWitness :
    let φ : QBF3 := ⟨1, []⟩
    let P := bmsw22LiteralFig7bProto φ
    let i1 : Fin (2 * φ.m) := ⟨1, by decide⟩
    let r0 : Fin P.dim := ⟨0, Nat.zero_lt_one⟩
    RBCanWrite P 0 r0 (pQBF_litSym φ i1 true) ∧ ¬ RBCanWrite P 0 r0 (pQBF_litSym φ i1 false)
  -- Complete round-based `PSPACE`-completeness theorem (`Waldburger23 Theorem 20`).
  theorem20 :
    (∀ (P : RBProtocol) (ψ : RBFormula P.numStates P.dim P.numData),
      (RBPRPConcrete P ψ ↔ RBPRP P ψ) ∧
      ((∀ φ, RBAPC.closed φ ∈ formulaAPCs ψ → φ.isClosed = true) →
        (RBPRP P ψ ↔ ∃ tr : Alg1Trace P ψ, ∀ k (hk : k ≤ tr.K),
          (tr.T k hk).steps.length ≤ (effVis P + 2) * (P.numStates * (2 * P.v + 5) + P.dim))) ∧
      alg1StateBits P ψ ≤
        140 * ((P.size + 2) * (P.size + 2) * (P.size + 2) * (P.size + 2)) +
          3 * ((rbFormulaSize ψ + rbFormulaMaxConst ψ + rbFormulaAtomCount ψ + 1) *
               (rbFormulaSize ψ + rbFormulaMaxConst ψ + rbFormulaAtomCount ψ + 1))) ∧
    (∀ (State : Type) (Step : State → State → Prop) (Accept : State → Prop)
        (B k₀ : Nat) (enc : State → List Bool),
      (∀ s, (enc s).length = B) → (∀ s₁ s₂, enc s₁ = enc s₂ → s₁ = s₂) →
      ∀ s₀, (∃ (K : Nat) (run : (k : Nat) → k ≤ K → State), run 0 (Nat.zero_le K) = s₀ ∧
        (∀ k (hk : k < K), Step (run k (by omega)) (run (k + 1) (by omega))) ∧
        Accept (run K (Nat.le_refl K))) →
      ∃ (K : Nat) (run : (k : Nat) → k ≤ K → State), K ≤ k₀ + 2 ^ B ∧ run 0 (Nat.zero_le K) = s₀ ∧
        (∀ k (hk : k < K), Step (run k (by omega)) (run (k + 1) (by omega))) ∧
        Accept (run K (Nat.le_refl K))) ∧
    (∀ φ : QBF3,
      (pQBF φ).Uninitialized ∧ (pQBF φ).WellFormed ∧
      (pQBF φ).v = 0 ∧ (pQBF φ).dim = 1 ∧
      (pQBF φ).size ≤ 9 * φ.clauses.length + 70 * φ.m + 17 ∧
      (RBPRPConcrete (pQBF φ) (.apc (.existsK (.atom (.populated (pQBF_qerr φ) (.varPlus 0))))) ↔
        evalQBF3 φ = true))

/-- Combined master package unifying all `Waldburger23` suites and executable `3-QBF` checks. -/
structure Waldburger23MasterSuite : Prop where
  -- Core operational semantics and normal-form suite.
  core : SharedMemoryCoreSuite
  -- Roundless `P` vs `NP`-completeness dichotomy suite.
  roundless : RoundlessDichotomySuite
  -- Round-based `PSPACE`-completeness suite.
  roundBased : RoundBasedPSPACESuite
  -- Covered error state witness for the valid `1`-pair `3-QBF` instance.
  validQbfWitness : RBCover (pQBF qbf3ValidWitness) (pQBF_qerr qbf3ValidWitness)
  -- Unreachable error state witness for the invalid `1`-pair `3-QBF` instance.
  invalidQbfWitness : ¬ RBCover (pQBF qbf3InvalidWitness) (pQBF_qerr qbf3InvalidWitness)

/-- Construct the unified master theorem certifying the full `Waldburger23` formalization. -/
theorem waldburger23_shared_memory_prp_master : Waldburger23MasterSuite :=
  { core :=
      { rlCopycat := rl_copycat
        rlProp7 := rl_proposition_7
        rlFormulaEquiv := rlFormula_concrete_iff_abstract
        rlNormalForm := rl_normalForm_exists
        rlNormalFormDimSharp := rl_normalForm_dim_necessary
        rbCopycat := rb_copycat
        rbProp16 := rb_proposition_16
        rbNormalForm := rb_normalForm_exists
        rbNormalFormDimSharp := rb_normalForm_dim_necessary }
    roundless :=
      { coverIffConcrete := rlCover_iff_concrete
        targetIffDnf := rlTarget_iff_dnfPRP
        coverToTarget := rlCover_iff_target_joker
        prpInNP := rlPRP_iff_exists_poly_cert
        satToCover := pSAT_cover_iff
        uninitDim1PrpSat := rlPRP_uninit_dim1_iff_threeSAT
        uninitCoverInP := uninitCoverSat_iff
        fixedDimCover := fixedDimCoverSat_iff
        mergeSameFwo := rl_merge_same_fwo
        cvpToCover := pCVP_cover_iff
        lemmaA3 := rl_lemma_A3_iff
        lemmaA4 := rl_lemma_A4_nonempty
        alg2Exact := alg2DNFPRP_iff
        satToTarget := pSAT_target_iff
        alg2Bug1ZeroStep := alg2_bug1_zero_step_witness
        alg2Bug2Contradiction := alg2_bug2_contradictory_clause_rejected
        alg2Bug3TwoWriter := alg2_bug3_two_writer_witness }
    roundBased :=
      { lemmaB6 := rb_lemma_B6
        lemmaB6Counterexample := lemmaB6_w0_v0_counterexample
        lemma21 := rb_lemma_21
        alg1IncAtKCounterexample := alg1_accept_inc_at_K_counterexample
        lemmaB12Refutation := lemmaB12_paper_bound_refutation
        uninitMerge := uninit_rb_merge_exec
        lemma25 := bmsw22_lemma_25
        lemma24 := pQBF_lemma24
        lemma27 := pQBF_lemma27
        qbfCover := pQBF_cover_iff
        fig7bBugWitness := bmsw22_fig7b_bug_witness
        theorem20 := waldburger23_theorem20_pspace_complete }
    validQbfWitness := qbf3_valid_witness_covered
    invalidQbfWitness := qbf3_invalid_witness_uncovered }

end Suites

end PNP.Waldburger23SharedMemoryPRPAtlas
