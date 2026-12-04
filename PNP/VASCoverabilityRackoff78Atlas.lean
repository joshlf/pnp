/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Rack78VectorAddSysCore
import PNP.Rack78CoveringInductionCore
import PNP.Rack78EXPSPACEComplexityTheorem
import PNP.SelfReduciblePSPACE
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.ComputablePeanoProof
import PNP.SATTimeSpaceTradeoff
import PNP.GrandBarrierSynthesis

/-!
# Vector Addition System Coverability and Boundedness in `EXPSPACE`: Rackoff (1978) Atlas

This module integrates the formalization of Charles Rackoff, *The covering and boundedness
problems for vector addition systems*, *Theoretical Computer Science* 6(2):223–231 (1978),
`doi:10.1016/0304-3975(78)90036-1`, across five live modules in the repository:

1. **Bridge 1 — `PSPACE` (`QBF`) vs. `EXPSPACE` VAS Coverability & Boundedness
   (`rack78_pspace_qbf_vs_expspace_vas_bridge`):**
   contrasts the `PSPACE` self-reducible `QBF` regime (`PNP.SelfReduciblePSPACE`:
   `passesQBFLocalTests_iff_correct`, `no_uniform_qbf_collapsing_solver`) with Rackoff's
   doubly-exponential short-path theorems (`rack78_cover_short_path_bound`,
   `rack78_unbounded_short_witness`), computable `EXPSPACE` Savitch deciders
   (`rack78_coverability_in_expspace`, `rack78_boundedness_in_expspace`), and the `2^k - 1`
   exponential shortest-path separation (`rack78_self_covering_pump_separation`).
2. **Bridge 2 — Alternating Space/Time & Savitch Simulations (`rack78_cks_savitch_hierarchy_bridge`):**
   links the Savitch midpoint-splitting architecture of `PNP.CKSAPTimeEqPSPACETheorem`
   (`aptime_pspace_simulations`, `apspace_exptime_simulations`, `qbf_in_dspace`, `sigma_in_dspace`)
   with Rackoff's `EXPSPACE` bounded-box Savitch deciders (`vasCoverSavitch`, `vasBoundedSavitch`).
3. **Bridge 3 — Decidable `EXPSPACE` VAS vs. Proof Verification in Peano Arithmetic
   (`rack78_expspace_vs_peano_proof_bridge`):**
   situates Rackoff's total computable `EXPSPACE` decision procedures for VAS coverability and
   boundedness alongside the primitive-recursive Peano proof checker of `PNP.ComputablePeanoProof`
   (`checkProofPeanoNat_iff`, `primrecPred_proof_peano`), illustrating the decidability landscape
   from `EXPSPACE` below non-elementary arithmetic and undecidable first-order provability.
4. **Bridge 4 — `EXPSPACE` Path Compression vs. `SAT` Time–Space Tableau Tradeoffs
   (`rack78_expspace_vs_sat_timespace_bridge`):**
   contrasts Rackoff's coordinate-by-coordinate induction and Steinitz cone compression against the
   quartic $\Theta(T^4)$ unary Cook–Levin tableau lower bounds and indirect-diagonalization
   exponent ceilings of `PNP.SATTimeSpaceTradeoff` (`compileTableauWord_quartic_lower_bound`,
   `indirect_diag_ceiling_barrier`, `indirect_diag_barrier_model`).
5. **Bridge 5 — Grand Complexity Atlas Synthesis (`vas_coverability_rackoff78_atlas`):**
   packages Rackoff's complete coverability and boundedness `EXPSPACE` upper bounds, self-covering
   Dickson characterization, exponential binary-counter path separation, and concrete 2D Petri-net
   witnesses alongside the choice-free constructive separations of `PNP.GrandBarrierSynthesis`
   (`unconditional_constructive_separations_choice_free`).

## Honest Scope & Follow-Up Boundaries

- **Computational model:** `vasCoverSavitch` and `vasBoundedSavitch` are total computable
  deterministic Savitch midpoint-reachability deciders with exact mathematical equivalence to
  `Covers` and `IsBounded` and explicit stack-frame bit accounting (`coverSpaceBits`,
  `boundSpaceBits`) as well as nondeterministic register accounting (`nondetCoverSpaceBits`,
  `nondetBoundSpaceBits`). Compiling these functional Savitch algorithms into single-tape Turing
  machine transition tables is the standard unformalized step.
- **Lipton's (1976) lower bound (distinct companion result):** R. J. Lipton's `2^{Ω(√n)}`-space
  lower bound for VAS coverability (establishing `EXPSPACE`-hardness under log-space reductions)
  is a separate result outside Rackoff's (1978) `EXPSPACE` upper bounds.
- **Exact VAS reachability (distinct companion result):** exact reachability (`v ∈ Reachable W v₀`)
  was shown decidable by Mayr (1981) and Kosaraju (1982) and proved Ackermann-complete by
  Leroux–Schmitz (2019) and Czerwiński–Orlikowski (2021), far above Rackoff's `EXPSPACE` upper
  bound for coverability and boundedness.
-/

namespace PNP.VASCoverabilityRackoff78Atlas

open PNP.Rack78VectorAddSysCore
open PNP.Rack78CoveringInductionCore
open PNP.Rack78EXPSPACEComplexityTheorem
open PNP.SelfReduciblePSPACE
open PNP.CKSAlternatingTimeVsSpaceCore (dfsEval)
open PNP.CKSAPTimeEqPSPACETheorem
open PNP.ComputablePeanoProof
open PNP.SATTimeSpaceTradeoff
open PNP.GrandBarrierSynthesis
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic

/-! ## Section 1: Bridge to `PNP.SelfReduciblePSPACE` (`PSPACE` vs. `EXPSPACE` VAS) -/

/-- **Bridge 1 (`SelfReduciblePSPACE`):** contrasts the `PSPACE` self-reducible `QBF` regime
(`passesQBFLocalTests_iff_correct`, `no_uniform_qbf_collapsing_solver`) against Rackoff's
doubly-exponential short-path bounds and computable `EXPSPACE` Savitch deciders for VAS
coverability and boundedness. -/
theorem rack78_pspace_qbf_vs_expspace_vas_bridge :
    -- (1) Self-reducible `QBF` local-test characterization and uniform-oracle barrier:
    ((∀ run : BoundedQBFCandidate,
        (∀ qs f, qbfLocalTest run qs f = true) ↔ (∀ qs f, run qs f = some (evalQBF qs f))) ∧
      ¬ ∃ e : Nat, ∀ A : List Bool → Bool, QBFCollapsingOracle A →
        ∃ c k : Nat, ∀ x : List Bool, ∃ b : Bool,
          OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
          (b = true ↔ OracleQBF.Sat A x)) ∧
    -- (2) Rackoff `EXPSPACE` VAS coverability decider with explicit bit-space bounds:
    (∀ {k : ℕ}, 1 ≤ k → ∀ (Wlist : List (IntVec k)) (v₀ t : NatVec k),
      let R := max 1 (maxStep Wlist.toFinset)
      let M := maxEntry t
      let V₀ := maxEntry v₀
      let E := 2 ^ (4 * k * Nat.log 2 (k + 2))
      let S := Nat.size (V₀ + R + M + 2) + 1
      (vasCoverSavitch Wlist v₀ t = true ↔ Covers Wlist.toFinset v₀ t) ∧
      nondetCoverSpaceBits Wlist v₀ t ≤ 6 * (k + 1) * E * S ∧
      coverSpaceBits Wlist v₀ t ≤ 48 * k * (E ^ 2) * (S ^ 2)) ∧
    -- (3) Rackoff `EXPSPACE` VAS boundedness decider with explicit bit-space bounds:
    (∀ {k : ℕ}, 1 ≤ k → ∀ (Wlist : List (IntVec k)) (v₀ : NatVec k),
      let R := max 1 (maxStep Wlist.toFinset)
      let V₀ := maxEntry v₀
      let E := 2 ^ (8 * (k + 1) * Nat.log 2 (k + 2))
      let S := Nat.size (V₀ + R + k + 2) + 1
      (vasBoundedSavitch Wlist v₀ = true ↔ IsBounded Wlist.toFinset v₀) ∧
      nondetBoundSpaceBits Wlist v₀ ≤ 12 * (k + 1) * E * S ∧
      boundSpaceBits Wlist v₀ ≤ 96 * k * (E ^ 2) * (S ^ 2)) :=
  ⟨⟨passesQBFLocalTests_iff_correct, no_uniform_qbf_collapsing_solver⟩,
   fun hk Wlist v₀ t => rack78_coverability_in_expspace hk Wlist v₀ t,
   fun hk Wlist v₀ => rack78_boundedness_in_expspace hk Wlist v₀⟩

/-! ## Section 2: Bridge to `PNP.CKSAPTimeEqPSPACETheorem` (Savitch & Alternation) -/

/-- **Bridge 2 (`CKSAPTimeEqPSPACETheorem`):** connects the polynomial-space alternation and
path-replay simulations (`qbf_in_dspace`, `sigma_in_dspace`, `aptime_pspace_simulations`) with
Rackoff's doubly-exponential witness lengths and deterministic Savitch midpoint-splitting
deciders (`savitchReach_iff`, `rack78_coverability_in_expspace`). -/
theorem rack78_cks_savitch_hierarchy_bridge :
    -- (1) `TQBF ∈ PSPACE` via path replay and `Σ_k ⊆ APTIME ⊆ PSPACE` (CKS):
    ((∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
        dfsEval qbfATM ⟨qs, f⟩ qs.length [] = evalQBF qs f) ∧
      (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
        dfsEval (sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔ QPred m V k ex []) ∧
      (∀ L, PSPACE L → NPSPACE L) ∧
      (∀ L, APTIME L → APTIME (fun x => !L x))) ∧
    -- (2) Savitch midpoint reachability on bounded VAS boxes and Rackoff coverability:
    ((∀ {α : Type*} [DecidableEq α] {enum : List α},
        (∀ x : α, x ∈ enum) → ∀ (edge : α → α → Bool) (d : ℕ) (u v : α),
          savitchReach enum edge d u v = true ↔ ∃ m ≤ 2 ^ d, BoxWalk edge m u v) ∧
      (∀ {k : ℕ} (Wlist : List (IntVec k)) (v₀ t : NatVec k),
        vasCoverSavitch Wlist v₀ t = true ↔ Covers Wlist.toFinset v₀ t) ∧
      (∀ {k : ℕ} (Wlist : List (IntVec k)) (v₀ : NatVec k),
        vasBoundedSavitch Wlist v₀ = true ↔ IsBounded Wlist.toFinset v₀)) :=
  ⟨⟨fun qs f => (qbf_in_dspace qs f).1,
    fun m V k ex => (sigma_in_dspace m V k ex).1,
    aptime_pspace_simulations.2.1,
    aptime_pspace_simulations.2.2⟩,
   ⟨fun henum edge d u v => savitchReach_iff henum edge d u v,
    fun Wlist v₀ t => vasCoverSavitch_iff Wlist v₀ t,
    fun Wlist v₀ => vasBoundedSavitch_iff Wlist v₀⟩⟩

/-! ## Section 3: Bridge to `PNP.ComputablePeanoProof` (`EXPSPACE` vs. Arithmetic Proofs) -/

/-- **Bridge 3 (`ComputablePeanoProof`):** contrasts Rackoff's total computable `EXPSPACE` decision
procedures for VAS coverability and boundedness (`rack78_cover_short_path_bound`,
`rack78_unbounded_short_witness`) against the primitive-recursive proof verifier for Peano
Arithmetic (`checkProofPeanoNat_iff`, `primrecPred_proof_peano`). -/
theorem rack78_expspace_vs_peano_proof_bridge :
    -- (1) Primitive-recursive Peano proof checker:
    ((∀ d φ : Nat, checkProofPeanoNat d φ = true ↔ Proof Peano d φ) ∧
      PrimrecPred (fun p : Nat × Nat => Proof Peano p.1 p.2)) ∧
    -- (2) Doubly-exponential Rackoff witness bounds for VAS coverability and boundedness:
    ((∀ {k : ℕ} (W : Finset (IntVec k)) (v₀ t : NatVec k),
        Covers W v₀ t ↔
          ∃ p : List (IntVec k),
            p.length ≤ rackoffBound (max 1 (maxStep W)) (maxEntry t) k ∧
            p.length ≤ (max 1 (maxStep W) + maxEntry t + 2) ^ Nat.factorial (3 * k) ∧
            p.length ≤ (max 1 (maxStep W) + maxEntry t + 2) ^ (2 ^ (4 * k * Nat.log 2 (k + 2))) ∧
            ValidFrom W v₀ p ∧
            CoversOn Finset.univ (toIntVec t) (execInt (toIntVec v₀) p)) ∧
      (∀ {k : ℕ}, 1 ≤ k → ∀ (W : Finset (IntVec k)) (v₀ : NatVec k),
        ¬ IsBounded W v₀ ↔
          ∃ p₁ p₂ : List (IntVec k), p₂ ≠ [] ∧
            p₁.length + p₂.length ≤ rackoffSelfCoverBound k (max 1 (maxStep W)) k ∧
            p₁.length + p₂.length ≤
              (max 1 (maxStep W) + k + 2) ^ (2 ^ (8 * (k + 1) * Nat.log 2 (k + 2))) ∧
            ValidFrom W v₀ (p₁ ++ p₂) ∧
            intVecLt (execInt (toIntVec v₀) p₁) (execInt (toIntVec v₀) (p₁ ++ p₂)))) :=
  ⟨⟨checkProofPeanoNat_iff, primrecPred_proof_peano⟩,
   ⟨fun W v₀ t => rack78_cover_short_path_bound W v₀ t,
    fun hk W v₀ => rack78_unbounded_short_witness hk W v₀⟩⟩

/-! ## Section 4: Bridge to `PNP.SATTimeSpaceTradeoff` (Path Compression vs. Tableau Barriers) -/

/-- **Bridge 4 (`SATTimeSpaceTradeoff`):** situates Rackoff's exponential binary-counter path
separation (`binaryCounter_exponential_cover_separation`) alongside the quartic Cook–Levin unary
tableau lower bound and indirect-diagonalization exponent ceilings
(`compileTableauWord_quartic_lower_bound`, `indirect_diag_ceiling_barrier`,
`indirect_diag_barrier_model`). -/
theorem rack78_expspace_vs_sat_timespace_bridge :
    -- (1) Quartic unary Cook–Levin tableau lower bound and indirect-diagonalization ceiling:
    ((∀ (p : BinaryMachine.Program) (x : List Bool) (m T : Nat),
        20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
          (SATCertificate.compileTableauFormula p x m T)).card ∧
        200 * T ^ 4 ≤ (SATCertificate.compileTableauWord p x m T).length) ∧
      (∀ (D c ε a₀ : ℚ), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
        ¬ (D ^ 2 * c * (c + ε) < 2) ∧ ¬ (D ^ 3 * c ^ 2 * (c + ε) < 2)) ∧
      SATInDTIMESpace barrierModel 2 0) ∧
    -- (2) Exponential `2^k - 1` shortest covering-path separation and concrete 2D Petri nets:
    ((∀ k : ℕ,
        maxStep (binaryCounterW k) ≤ 1 ∧
        IsBounded (binaryCounterW k) (binaryCounterInit k) ∧
        Covers (binaryCounterW k) (binaryCounterInit k) (binaryCounterTarget k) ∧
        (∀ p : List (IntVec (2 * k)), ValidFrom (binaryCounterW k) (binaryCounterInit k) p →
          CoversOn Finset.univ (toIntVec (binaryCounterTarget k))
            (execInt (toIntVec (binaryCounterInit k)) p) →
          2 ^ k - 1 ≤ p.length)) ∧
      ¬ IsBounded pumpVAS2D ![1, 0] ∧
      (IsBounded conservingVAS2D ![2, 0] ∧
        Covers conservingVAS2D ![2, 0] ![0, 2] ∧
        ¬ Covers conservingVAS2D ![2, 0] ![1, 2])) :=
  ⟨⟨compileTableauWord_quartic_lower_bound,
    fun D c ε a₀ hD hc hε ha =>
      let h := indirect_diag_ceiling_barrier D c ε a₀ hD hc hε ha
      ⟨h.2.2.1, h.2.2.2.1⟩,
    indirect_diag_barrier_model⟩,
   rack78_self_covering_pump_separation⟩

/-! ## Section 5: Grand Capstone (`vas_coverability_rackoff78_atlas`) -/

/-- **Grand Capstone (`vas_coverability_rackoff78_atlas`):**
Unifies the complete Rackoff (1978) VAS coverability and boundedness formalization with the
choice-free constructive separations of `PNP.GrandBarrierSynthesis`:
1. Dickson self-covering equivalence (`unbounded_iff_exists_self_covering`);
2. Rackoff coverability short-path bound & `EXPSPACE` Savitch decider
   (`rack78_cover_short_path_bound`, `rack78_coverability_in_expspace`);
3. Rackoff boundedness short-witness bound & `EXPSPACE` Savitch decider
   (`rack78_unbounded_short_witness`, `rack78_boundedness_in_expspace`);
4. Exponential `2^k - 1` binary-counter shortest-path separation and concrete 2D Petri-net
   bounded/unbounded witnesses (`rack78_self_covering_pump_separation`);
5. Choice-free constructive separations from `PNP.GrandBarrierSynthesis`
   (`unconditional_constructive_separations_choice_free`). -/
theorem vas_coverability_rackoff78_atlas :
    -- (1) Dickson self-covering characterization of VAS unboundedness:
    (∀ {k : ℕ} (W : Finset (IntVec k)) (v₀ : NatVec k),
      ¬ IsBounded W v₀ ↔
        ∃ p₁ p₂ : List (IntVec k), p₂ ≠ [] ∧ ValidFrom W v₀ (p₁ ++ p₂) ∧
          intVecLt (execInt (toIntVec v₀) p₁) (execInt (toIntVec v₀) (p₁ ++ p₂))) ∧
    -- (2) Coverability in `EXPSPACE` (exact Savitch decider + explicit bit bounds):
    (∀ {k : ℕ}, 1 ≤ k → ∀ (Wlist : List (IntVec k)) (v₀ t : NatVec k),
      let R := max 1 (maxStep Wlist.toFinset)
      let M := maxEntry t
      let V₀ := maxEntry v₀
      let E := 2 ^ (4 * k * Nat.log 2 (k + 2))
      let S := Nat.size (V₀ + R + M + 2) + 1
      (vasCoverSavitch Wlist v₀ t = true ↔ Covers Wlist.toFinset v₀ t) ∧
      nondetCoverSpaceBits Wlist v₀ t ≤ 6 * (k + 1) * E * S ∧
      coverSpaceBits Wlist v₀ t ≤ 48 * k * (E ^ 2) * (S ^ 2)) ∧
    -- (3) Boundedness in `EXPSPACE` (exact Savitch decider + explicit bit bounds):
    (∀ {k : ℕ}, 1 ≤ k → ∀ (Wlist : List (IntVec k)) (v₀ : NatVec k),
      let R := max 1 (maxStep Wlist.toFinset)
      let V₀ := maxEntry v₀
      let E := 2 ^ (8 * (k + 1) * Nat.log 2 (k + 2))
      let S := Nat.size (V₀ + R + k + 2) + 1
      (vasBoundedSavitch Wlist v₀ = true ↔ IsBounded Wlist.toFinset v₀) ∧
      nondetBoundSpaceBits Wlist v₀ ≤ 12 * (k + 1) * E * S ∧
      boundSpaceBits Wlist v₀ ≤ 96 * k * (E ^ 2) * (S ^ 2)) ∧
    -- (4) Exponential shortest-path separation & concrete 2D Petri-net witnesses:
    ((∀ k : ℕ,
        maxStep (binaryCounterW k) ≤ 1 ∧
        IsBounded (binaryCounterW k) (binaryCounterInit k) ∧
        Covers (binaryCounterW k) (binaryCounterInit k) (binaryCounterTarget k) ∧
        (∀ p : List (IntVec (2 * k)), ValidFrom (binaryCounterW k) (binaryCounterInit k) p →
          CoversOn Finset.univ (toIntVec (binaryCounterTarget k))
            (execInt (toIntVec (binaryCounterInit k)) p) →
          2 ^ k - 1 ≤ p.length)) ∧
      ¬ IsBounded pumpVAS2D ![1, 0] ∧
      (IsBounded conservingVAS2D ![2, 0] ∧
        Covers conservingVAS2D ![2, 0] ![0, 2] ∧
        ¬ Covers conservingVAS2D ![2, 0] ![1, 2])) ∧
    -- (5) Constructive choice-free separations from `PNP.GrandBarrierSynthesis`:
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) :=
  ⟨fun W v₀ => unbounded_iff_exists_self_covering W v₀,
   fun hk Wlist v₀ t => rack78_coverability_in_expspace hk Wlist v₀ t,
   fun hk Wlist v₀ => rack78_boundedness_in_expspace hk Wlist v₀,
   rack78_self_covering_pump_separation,
   ⟨unconditional_constructive_separations_choice_free.1,
    unconditional_constructive_separations_choice_free.2.1⟩⟩

end PNP.VASCoverabilityRackoff78Atlas
