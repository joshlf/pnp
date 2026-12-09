/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AADK25v1ProofAnalysisCore
import PNP.AADK25v1S12ResLowerBoundVC
import PNP.AADK25v1ProofAnalysisPISigma
import PNP.ClockedClassRefutationAndKernelCore
import PNP.DAGResolutionVerifier
import PNP.BinarySATToCanonicalCNF
import PNP.ProofAutomatabilityCore
import PNP.PolyTimeTransducerBridge
import PNP.OptimalProofSystems
import PNP.ResolutionAutomatabilityHardness

/-!
# Additive Refutations of Unclocked Proof-Analysis Carriers & Clocked `BinaryMachine` Core

This module provides:

1. **Formal Additive Refutations of Unclocked Proof-Analysis Interfaces (`Section 1`):**
   Audits and formally refutes the unclocked interfaces of `PNP.AADK25v1ProofAnalysisCore` and
   `PNP.AADK25v1ProofAnalysisPISigma` (formalizing Arteche, Atserias, de Rezende, and Khaniki,
   *The Proof Analysis Problem*, FOCS 2025, `https://doi.org/10.1109/focs63196.2025.00133`):
   - All four primary unclocked predicates collapse unconditionally to `True`:
     `SystemAutomatableOn` (`c := 1, k := 1, p := pOpt`), `SystemWeaklyAutomatableOn`
     (`Q := S, c := 1, k := 1, q := pOpt`), `PAPDecider` (unclocked brute-force SAT), and
     `EFExtractionWitness` (unclocked brute-force assignment finder).
   - Six hidden co-defects are formally refuted:
     (a) `oracleUnsatSystem` satisfies `AbstractCRSystem`, `PolyBounded`, `Simulates`, and
         `PSimulates` for every system without `NP = coNP` (and persists under nontrivial proof
         types);
     (b) unclocked `AbstractCRSystem.Simulates` unconditionally implies `AbstractCRSystem.PSimulates`;
     (c) unclocked `AgnosticResLowerBoundGen` is unconditionally inhabited for every `AbstractCRSystem`
         and every sub-exponential threshold `sFn` (including every polynomial `sFn`) via
         `gridTseitinCNF`, without Vertex Cover or Cook–Pitassi;
     (d) Proposition 5.10 part 3's conclusion holds unconditionally from `S.Simulates EF` alone,
         discarding both `PAPDecider S sFn` and `CNF.Unsatisfiable F`;
     (e) Theorem 8.2's `hAutoRef` premise holds unconditionally by `EF.complete`, and Proposition
         3.6's unclocked `auto` premise and unclocked `satDec` conclusion both hold unconditionally;
     (f) the unclocked Theorem 9.8, Theorem 9.9 (part 1), Theorem 9.10 (part 2), and Corollary 9.11
         statements collapse to `True → True` or `True ↔ True`.

2. **Uniform Clocked `BinaryMachine` Proof-Analysis Kernel (`Section 2`):**
   - Defines `taggedEnc` and `taggedUnsatWord` lifting both plain CNFs and `Ref` formulas onto
     `OptimalProofSystems.ClockedVerifierFor`.
   - Defines `ClockedEncodedCRSystem`, `ClockedEncodedCRSystem.PolyBounded`, `Simulates`, and
     `PSimulates` (via `HeytingFPBinaryBridge.BMPolyTimeFn`), together with the canonical lifts
     `ofCookReckhowVerifier` and `clockedDagResCRSystem` (`dagResVerifier`).
   - Locks the proof-first packet convention `papPacket F pf := pf ++ encodeFormula F.toFormula`
     (avoiding leading-`true` collisions from `pairProof`'s unary length prefix) and defines
     `ClockedPAPDecider`, `ClockedEFExtractionWitness`, `ClockedSystemAutomatableOn`,
     `ClockedSystemBoundedAutomatableOn`, `ClockedSystemWeaklyAutomatableOn`, and
     `ClockedAgnosticResLowerBoundGen`.
   - Constructs `clockedQStarVerifier Q` and `clockedQStarCRSystem Q` over `BinaryMachine`, proving
     both `0`-step analyzability on every non-empty proof packet (`qStarProg`) and preservation of
     `PolyBoundedProofs Q`.

3. **Three-Layer Unconditional Anti-Collapse (`Section 3`):**
   - **Layer 1 (`k = 0` Prefix-Blindness Separation):** proves `BinaryMachine` prefix locality and
     shows that NO `k = 0` (`O(1)`-time) `BinaryMachine` can realize `ClockedPAPDecider` or
     `ClockedEFExtractionWitness` on `clockedDagResCRSystem` at any sub-exponential `sFn` (including
     `sFn n := 500 * n ^ 3`), separating `clockedDagResCRSystem` unconditionally from the `O(1)`
     analyzability of `clockedQStarCRSystem`.
   - **Layer 2 (Complexity-Theoretic Anti-Collapse):** proves exact equivalences between
     `ClockedSystemAutomatableOn (ofCookReckhowVerifier V) AllFormulaWords` and `Automatable V`, and
     between `ClockedSystemWeaklyAutomatableOn (ofCookReckhowVerifier V) AllFormulaWords` and
     `WeaklyAutomatable V`, showing that `¬ SATCertificate.InP SATCertificate.satWord` immediately
     refutes `ClockedSystemAutomatableOn clockedDagResCRSystem AllFormulaWords` (via live
     Atserias–Müller `https://doi.org/10.1145/3409472`).
   - **Layer 3 (Cantor Diagonal Anti-Collapse):** reuses Stage 1's countable diagonalization to
     confirm non-collapse of `ClockedAlternationCore.InBM_P` and `BMPolyTimeFn`, separating
     uncomputable translators from `ClockedEncodedCRSystem.PSimulates`.
-/

set_option autoImplicit false

namespace PNP.ClockedAADK25ProofAnalysisRefutationAndCore

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.DAGResolutionWordCore
open PNP.DAGResolutionVerifier
open PNP.BinarySATCodecBridge
open PNP.BinarySATToCanonicalCNF
open PNP.BinaryMachine hiding Word
open PNP.SATCertificate hiding Word
open PNP.OptimalProofSystems
open PNP.ProofAutomatabilityCore
open PNP.HeytingRefutationLattice
  (pairWord unpairWord fstWord sndWord pairWord_length fstWord_pairWord sndWord_pairWord
    unpairWord_pairWord fstWord_length_le sndWord_length_le)
open PNP.HeytingFPBinaryBridge hiding blanks
open PNP.PolyTimeTransducerBridge hiding Word
open PNP.ResolutionAutomatabilityHardness
open PNP.AADK25v1ProofAnalysisCore
open PNP.AADK25v1S12ResLowerBoundVC
open PNP.AADK25v1ProofAnalysisPISigma
open PNP.ClockedClassRefutationAndKernelCore (exists_not_inBM_P exists_not_in_countable_class
  corePolyTimeBool_iff_inBM_P)

/-- Binary word alias (`List Bool`) shared across the clocked proof-analysis kernel. -/
abbrev BWord := List Bool

/-! ## Section 1: Formal Additive Refutations of Unclocked AADK '25 Carriers & Co-Defects -/

section UnclockedRefutations

/-- Constructive list of all `2 ^ n` Boolean assignments `Assignment n` (choice-free). -/
def allAssignments : (n : Nat) → List (Assignment n)
  | 0 => [Fin.elim0]
  | n + 1 =>
      (allAssignments n).flatMap fun α =>
        [Fin.cases false α, Fin.cases true α]

/-- Every `α : Assignment n` occurs in `allAssignments n`. -/
theorem mem_allAssignments : ∀ {n : Nat} (α : Assignment n), α ∈ allAssignments n
  | 0, α => by
      have h : α = Fin.elim0 := funext fun i => i.elim0
      subst h
      exact List.mem_singleton_self _
  | n + 1, α => by
      simp only [allAssignments, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
      refine ⟨fun i => α i.succ, mem_allAssignments (fun i => α i.succ), ?_⟩
      cases h0 : α 0 with
      | false =>
          left
          funext i
          refine Fin.cases ?_ (fun j => rfl) i
          exact h0
      | true =>
          right
          funext i
          refine Fin.cases ?_ (fun j => rfl) i
          exact h0

/-- Constructive brute-force satisfying-assignment finder for `CNF n` (choice-free). -/
def findSatCNF {n : Nat} (F : CNF n) : Option (Assignment n) :=
  (allAssignments n).find? fun α => CNF.eval F α

/-- Soundness and completeness of brute-force `findSatCNF`. -/
theorem findSatCNF_spec {n : Nat} (F : CNF n) :
    match findSatCNF F with
    | some α => CNF.eval F α = true
    | none => CNF.Unsatisfiable F := by
  dsimp only [findSatCNF]
  cases hf : (allAssignments n).find? (fun α => CNF.eval F α) with
  | some α =>
      exact List.find?_some hf
  | none =>
      intro α
      have hnot : CNF.eval F α ≠ true := by
        intro htr
        exact List.find?_eq_none.mp hf α (mem_allAssignments α) htr
      cases hev : CNF.eval F α with
      | false => rfl
      | true => exact False.elim (hnot hev)

/-- Constructive brute-force Boolean CNF satisfiability decider (`0` `Classical.choice`). -/
def decideCNF {n : Nat} (F : CNF n) : Bool :=
  (findSatCNF F).isSome

/-- Exact correctness of brute-force `decideCNF`. -/
theorem decideCNF_eq_true_iff {n : Nat} (F : CNF n) :
    decideCNF F = true ↔ ∃ α : Assignment n, CNF.eval F α = true := by
  have hsp := findSatCNF_spec F
  dsimp only [decideCNF]
  cases hf : findSatCNF F with
  | some α =>
      rw [hf] at hsp
      simp only [Option.isSome_some, true_iff]
      exact ⟨α, hsp⟩
  | none =>
      rw [hf] at hsp
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
      rintro ⟨α, hα⟩
      have hu := hsp α
      rw [hα] at hu
      cases hu

/-- **Primary Refutation 1 (`SystemAutomatableOn` Total Collapse):**
Setting `c := 1, k := 1, p := pOpt` proves `SystemAutomatableOn S Dom` unconditionally for EVERY
`AbstractCRSystem S` and EVERY domain predicate `Dom`. -/
theorem aadk25_unclocked_systemAutomatableOn_collapses_all (S : AbstractCRSystem)
    (Dom : ∀ {n : Nat}, CNF n → Prop) :
    SystemAutomatableOn S Dom :=
  ⟨1, 1, fun _ _ pOpt hpOpt => ⟨pOpt, hpOpt, by simp only [Nat.one_mul, Nat.pow_one]; omega⟩⟩

/-- **Primary Refutation 2 (`SystemWeaklyAutomatableOn` Total Collapse):**
Setting `Q := S, c := 1, k := 1, q := pOpt` proves `SystemWeaklyAutomatableOn S Dom`
unconditionally for EVERY `AbstractCRSystem S` and EVERY domain predicate `Dom`. -/
theorem aadk25_unclocked_systemWeaklyAutomatableOn_collapses_all (S : AbstractCRSystem)
    (Dom : ∀ {n : Nat}, CNF n → Prop) :
    SystemWeaklyAutomatableOn S Dom :=
  ⟨S, 1, 1, fun _ _ pOpt hpOpt => ⟨pOpt, hpOpt, by simp only [Nat.one_mul, Nat.pow_one]; omega⟩⟩

/-- **Primary Refutation 3 (`PAPDecider` Total Collapse):**
Because `PAPDecider.dec` is an unclocked Lean function ignoring `π` and `s`, brute-force `decideCNF`
unconditionally inhabits `PAPDecider Q sFn` for EVERY `AbstractCRSystem Q` and EVERY `sFn`. -/
theorem aadk25_unclocked_papDecider_collapses_all (Q : AbstractCRSystem) (sFn : Nat → Nat) :
    Nonempty (PAPDecider Q sFn) :=
  ⟨{ dec := fun F _ _ => decideCNF F
     spec := fun F _ _ _ _ => decideCNF_eq_true_iff F }⟩

/-- **Primary Refutation 4 (`EFExtractionWitness` Total Collapse):**
Because `EFExtractionWitness.extract` is an unclocked Lean function ignoring `p : EF.Proof`,
brute-force `findSatCNF` unconditionally inhabits `EFExtractionWitness EF` for EVERY `EF`. -/
theorem aadk25_unclocked_efExtractionWitness_collapses_all (EF : AbstractCRSystem) :
    Nonempty (EFExtractionWitness EF) :=
  ⟨{ sFn := fun n => 500 * n ^ 3
     sFn_ge := fun _ => Nat.le_refl _
     extract := fun F _ => findSatCNF F
     extract_spec := fun F _ _ => findSatCNF_spec F }⟩

/-- **Hidden Co-Defect 1 Witness (`oracleUnsatSystem`):**
Because `AbstractCRSystem` has no polynomial-time verifier, the 1-bit oracle system with
`Proof := Unit`, `proofSize _ := 1`, and `provesUnsat T _ := CNF.Unsatisfiable T.toCNF` is a valid
`AbstractCRSystem` with constant proof size `1` (without `NP = coNP`). -/
def oracleUnsatSystem : AbstractCRSystem where
  Proof := Unit
  proofSize _ := 1
  provesUnsat T _ := CNF.Unsatisfiable T.toCNF
  sound h := h
  complete h := ⟨(), h⟩

/-- `oracleUnsatSystem` is unconditionally `PolyBounded` (`c := 1, k := 0`), demonstrating that
`AbstractCRSystem.PolyBounded` does not entail `NP = coNP`. -/
theorem aadk25_oracleUnsatSystem_polyBounded : oracleUnsatSystem.PolyBounded :=
  ⟨1, 0, fun _ h => ⟨(), h, by simp [oracleUnsatSystem]⟩⟩

/-- `oracleUnsatSystem` unconditionally `Simulates` and `PSimulates` EVERY `AbstractCRSystem`. -/
theorem aadk25_oracleUnsatSystem_simulates_and_pSimulates_all (S : AbstractCRSystem) :
    oracleUnsatSystem.Simulates S ∧ Nonempty (oracleUnsatSystem.PSimulates S) := by
  refine ⟨⟨1, 0, fun T π hπ => ⟨(), S.sound hπ, by simp [oracleUnsatSystem]⟩⟩,
    ⟨{ tr := fun _ _ => ()
       c := 1
       k := 0
       preserves := fun _ _ hπ => S.sound hπ
       size_le := fun _ _ => by simp [oracleUnsatSystem] }⟩⟩

/-- Even requiring an infinite/non-singleton proof carrier (`Nat` with nontrivial proof sizes)
does not prevent an unclocked `AbstractCRSystem` from being unconditionally `PolyBounded`:
`nonTrivialOracleUnsatSystem` encodes `Nat` proofs of size `1` for every unsatisfiable CNF while
accepting arbitrary proof tags. -/
def nonTrivialOracleUnsatSystem : AbstractCRSystem where
  Proof := Nat
  proofSize k := k + 1
  provesUnsat T _ := CNF.Unsatisfiable T.toCNF
  sound h := h
  complete h := ⟨0, h⟩

/-- Refutation of nontriviality-only fixes for `AbstractCRSystem`: `nonTrivialOracleUnsatSystem`
has infinitely many distinct proofs of unbounded sizes yet remains unconditionally `PolyBounded`
and simulates every `AbstractCRSystem` in proof size `1`. -/
theorem aadk25_nonTrivialOracleUnsatSystem_vacuous (S : AbstractCRSystem) :
    nonTrivialOracleUnsatSystem.PolyBounded ∧
    (∀ m : Nat, ∃ p : nonTrivialOracleUnsatSystem.Proof,
      m < nonTrivialOracleUnsatSystem.proofSize p) ∧
    Nonempty (nonTrivialOracleUnsatSystem.PSimulates S) := by
  refine ⟨⟨1, 0, fun _ h => ⟨(0 : Nat), h, by simp [nonTrivialOracleUnsatSystem]⟩⟩,
    fun m => ⟨(m : Nat), by simp [nonTrivialOracleUnsatSystem]⟩,
    ⟨{ tr := fun _ _ => (0 : Nat)
       c := 1
       k := 0
       preserves := fun _ _ hπ => S.sound hπ
       size_le := fun _ _ => by simp [nonTrivialOracleUnsatSystem] }⟩⟩

/-- **Hidden Co-Defect 2 Refutation (`Simulates → PSimulates` Collapse):**
Because `AbstractCRSystem.PSimulates.tr` is an arbitrary unclocked Lean function, mere proof-size
simulation `Q.Simulates S` unconditionally implies `Nonempty (Q.PSimulates S)` for EVERY pair of
`AbstractCRSystem`s (collapsing `p`-simulation to non-uniform simulation). -/
theorem aadk25_unclocked_simulates_implies_pSimulates {Q S : AbstractCRSystem}
    (hsim : Q.Simulates S) : Nonempty (Q.PSimulates S) := by
  classical
  obtain ⟨c, k, hQ⟩ := hsim
  have hunsat0 : CNF.Unsatisfiable (TaggedCNF.plain ([[]] : CNF 0)).toCNF := fun _ => rfl
  obtain ⟨π₀, _⟩ := Q.complete hunsat0
  let s₀ := Q.proofSize π₀
  refine ⟨{
    tr := fun T π =>
      if h : S.provesUnsat T π then (hQ T π h).choose else π₀
    c := max c s₀
    k := k
    preserves := fun T π hπ => by
      simp only [hπ, ↓reduceDIte]
      exact (hQ T π hπ).choose_spec.1
    size_le := fun T π => by
      have hTpos : 1 ≤ T.instSize := by cases T <;> simp [TaggedCNF.instSize]
      have hpow1 : 1 ≤ (T.instSize + S.proofSize π) ^ k :=
        Nat.one_le_pow k _ (by omega)
      by_cases hπ : S.provesUnsat T π
      · simp only [hπ, ↓reduceDIte]
        exact le_trans (hQ T π hπ).choose_spec.2
          (Nat.mul_le_mul_right _ (Nat.le_max_left c s₀))
      · simp only [hπ, ↓reduceDIte]
        calc Q.proofSize π₀ = s₀ * 1 := (Nat.mul_one s₀).symm
          _ ≤ max c s₀ * (T.instSize + S.proofSize π) ^ k :=
              Nat.mul_le_mul (Nat.le_max_right c s₀) hpow1
  }⟩

/-- Helper: `aadkRefCNF (gridTseitinCNF m hm) s` is unconditionally unsatisfiable whenever
`2 * s + 1 < 2 ^ (m ^ 2 / 4096)`. -/
theorem aadkRefCNF_gridTseitin_unsat {m s : Nat} (hm : 2 ≤ m)
    (hs : 2 * s + 1 < 2 ^ (m ^ 2 / 4096)) :
    CNF.Unsatisfiable (aadkRefCNF (gridTseitinCNF m hm) s) := by
  intro τ
  cases hτ : CNF.eval (aadkRefCNF (gridTseitinCNF m hm) s) τ with
  | false => rfl
  | true =>
      exfalso
      let dec := aadkRefCNF_sat_implies_dagResProof (gridTseitinCNF m hm) s τ hτ
      have hlb := gridTseitin_dag_resolution_lower_bound m hm dec.1
      have hle := dec.2
      omega

/-- Helper: every polynomial growth bound `C * (N + 1) ^ d` is eventually beaten by
`2 ^ (m ^ 2 / 4096)` at `N = grid4NumE m`, with `m ≥ mMin`. -/
theorem exists_grid_beats_poly (C d mMin : Nat) :
    ∃ (m : Nat), 2 ≤ m ∧ mMin ≤ m ∧
      2 * (C * (grid4NumE m + 1) ^ d + 1) + 1 < 2 ^ (m ^ 2 / 4096) := by
  let B := 4 * d + 1
  have hexp : ∀ k : Nat, 3 ≤ k → 2 * k + 1 ≤ 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih => rw [Nat.pow_succ]; omega
  -- Pick `t` large enough that `2 ^ t > 2 * (C + 1) * 5 ^ d` and `t ≥ max mMin 128`,
  -- then set `m := 64 * (t * (B + 1))` so `m ^ 2 / 4096 = (t * (B + 1)) ^ 2`.
  let K := max (2 * (C + 1) * 5 ^ d + 16) (max (mMin + 2) (B + 16))
  let t := max K (4 * B + 16)
  let m := 64 * (t * (B + 1))
  have ht_ge : 16 ≤ t := by dsimp only [t, K, B]; omega
  have hprod_pos : 1 ≤ t * (B + 1) := Nat.mul_pos (by omega) (by dsimp only [B]; omega)
  have hm2 : 2 ≤ m := by dsimp only [m]; omega
  have hmMin : mMin ≤ m := by
    have ht : mMin ≤ t := by dsimp only [t, K]; omega
    have h1 : t ≤ t * (B + 1) := Nat.le_mul_of_pos_right t (by dsimp only [B]; omega)
    dsimp only [m]; omega
  refine ⟨m, hm2, hmMin, ?_⟩
  have hsq : m ^ 2 / 4096 = (t * (B + 1)) ^ 2 := by
    have hm_sq : m ^ 2 = 4096 * (t * (B + 1)) ^ 2 := by dsimp only [m]; ring
    rw [hm_sq, Nat.mul_div_right _ (by decide)]
  rw [hsq]
  have hnumE : grid4NumE m + 1 ≤ 5 * m ^ 4 := by
    have hm1 : 1 ≤ m ^ 4 := Nat.one_le_pow 4 m (by omega)
    have h4 : grid4NumE m ≤ 4 * m ^ 4 := by
      dsimp only [grid4NumE]
      have hsub := Nat.mul_le_mul_left (4 * (m * (m * m))) (Nat.sub_le m 1)
      have hpow : 4 * (m * (m * m)) * m = 4 * m ^ 4 := by ring
      have hre : 4 * (m * (m * (m * (m - 1)))) = 4 * (m * (m * m)) * (m - 1) := by ring
      omega
    omega
  have hpow_d : (grid4NumE m + 1) ^ d ≤ 5 ^ d * m ^ (4 * d) := by
    calc (grid4NumE m + 1) ^ d ≤ (5 * m ^ 4) ^ d := Nat.pow_le_pow_left hnumE d
      _ = 5 ^ d * (m ^ 4) ^ d := Nat.mul_pow 5 (m ^ 4) d
      _ = 5 ^ d * m ^ (4 * d) := by rw [← Nat.pow_mul]
  have hm_lt_pow : m ≤ 2 ^ (t + 6) := by
    have htb : t * (B + 1) ≤ 2 ^ t := by
      have hhalf : 8 ≤ t / 2 := by omega
      have h2half : t ≤ 2 ^ (t / 2) := by
        have hlt := hexp (t / 2) (by omega)
        omega
      have hBhalf : B + 1 ≤ 2 ^ (t / 2) := by
        have hle : B + 1 ≤ t / 2 := by dsimp only [t, K, B]; omega
        have hlt := hexp (t / 2) (by omega)
        omega
      calc t * (B + 1) ≤ 2 ^ (t / 2) * 2 ^ (t / 2) := Nat.mul_le_mul h2half hBhalf
        _ = 2 ^ (t / 2 + t / 2) := (Nat.pow_add 2 _ _).symm
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
    calc m = 64 * (t * (B + 1)) := rfl
      _ ≤ 2 ^ 6 * 2 ^ t := Nat.mul_le_mul_left 64 htb
      _ = 2 ^ (6 + t) := (Nat.pow_add 2 6 t).symm
      _ = 2 ^ (t + 6) := by rw [Nat.add_comm]
  have hlhs_le : 2 * (C * (grid4NumE m + 1) ^ d + 1) + 1 < 2 ^ (t + (4 * d) * (t + 6)) := by
    have hcoeff : 2 * (C + 1) * 5 ^ d + 4 ≤ t := by dsimp only [t, K]; omega
    have ht_lt : t < 2 ^ t := by have := hexp t (by omega); omega
    have hm4d : m ^ (4 * d) ≤ 2 ^ ((4 * d) * (t + 6)) := by
      calc m ^ (4 * d) ≤ (2 ^ (t + 6)) ^ (4 * d) := Nat.pow_le_pow_left hm_lt_pow (4 * d)
        _ = 2 ^ ((t + 6) * (4 * d)) := (Nat.pow_mul 2 _ _).symm
        _ = 2 ^ ((4 * d) * (t + 6)) := by rw [Nat.mul_comm]
    have h1_le : 1 ≤ m ^ (4 * d) := Nat.one_le_pow _ _ (by omega)
    have hstep1 : 2 * (C * (grid4NumE m + 1) ^ d + 1) + 1 ≤ (2 * (C + 1) * 5 ^ d + 3) * m ^ (4 * d) := by
      have hC : C * (grid4NumE m + 1) ^ d ≤ C * (5 ^ d * m ^ (4 * d)) :=
        Nat.mul_le_mul_left C hpow_d
      have h5pos : 1 ≤ 5 ^ d := Nat.one_le_pow d 5 (by decide)
      have hmul : 2 * (C * (5 ^ d * m ^ (4 * d))) = (2 * C * 5 ^ d) * m ^ (4 * d) := by ring
      have h3 : 3 ≤ 3 * m ^ (4 * d) := Nat.le_mul_of_pos_right 3 h1_le
      have h2c : 2 * C * 5 ^ d + 3 ≤ 2 * (C + 1) * 5 ^ d + 3 := by
        have : 2 * C * 5 ^ d ≤ 2 * (C + 1) * 5 ^ d :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      calc 2 * (C * (grid4NumE m + 1) ^ d + 1) + 1
          ≤ 2 * (C * (5 ^ d * m ^ (4 * d))) + 3 := by omega
        _ = (2 * C * 5 ^ d) * m ^ (4 * d) + 3 := by rw [hmul]
        _ ≤ (2 * C * 5 ^ d) * m ^ (4 * d) + 3 * m ^ (4 * d) := Nat.add_le_add_left h3 _
        _ = (2 * C * 5 ^ d + 3) * m ^ (4 * d) := (Nat.add_mul _ _ _).symm
        _ ≤ (2 * (C + 1) * 5 ^ d + 3) * m ^ (4 * d) := Nat.mul_le_mul_right _ h2c
    have hstep2 : (2 * (C + 1) * 5 ^ d + 3) * m ^ (4 * d) < 2 ^ t * 2 ^ ((4 * d) * (t + 6)) := by
      have hstrict : 2 * (C + 1) * 5 ^ d + 3 < 2 ^ t := by omega
      have hpos : 0 < 2 ^ ((4 * d) * (t + 6)) := Nat.two_pow_pos _
      calc (2 * (C + 1) * 5 ^ d + 3) * m ^ (4 * d)
          ≤ (2 * (C + 1) * 5 ^ d + 3) * 2 ^ ((4 * d) * (t + 6)) := Nat.mul_le_mul_left _ hm4d
        _ < 2 ^ t * 2 ^ ((4 * d) * (t + 6)) := Nat.mul_lt_mul_of_pos_right hstrict hpos
    rw [← Nat.pow_add] at hstep2
    exact lt_of_le_of_lt hstep1 hstep2
  have hexp_le : t + (4 * d) * (t + 6) ≤ (t * (B + 1)) ^ 2 := by
    have ht16 : 16 ≤ t := by dsimp only [t, K, B]; omega
    have hB_ge : 4 * d + 1 = B := rfl
    have h1 : t + (4 * d) * (t + 6) ≤ B * (t + 6) := by
      rw [← hB_ge, Nat.add_mul, Nat.one_mul]; omega
    have h2 : t + 6 ≤ t * (B + 1) := by
      have : t * 2 ≤ t * (B + 1) := Nat.mul_le_mul_left t (by dsimp only [B]; omega)
      omega
    have h3 : B ≤ t * (B + 1) := by
      have : 1 * B ≤ t * (B + 1) := Nat.mul_le_mul (by omega) (by omega)
      omega
    calc t + (4 * d) * (t + 6) ≤ B * (t + 6) := h1
      _ ≤ (t * (B + 1)) * (t * (B + 1)) := Nat.mul_le_mul h3 h2
      _ = (t * (B + 1)) ^ 2 := (Nat.pow_two _).symm
  exact lt_of_lt_of_le hlhs_le (Nat.pow_le_pow_right (by decide) hexp_le)

/-- **Hidden Co-Defect 3 Refutation (`AgnosticResLowerBoundGen` Unclocked Cheating Witness):**
For EVERY `AbstractCRSystem EF` and EVERY threshold `sFn : Nat → Nat` beaten at some 4D grid size
`m ≥ 2` (in particular, EVERY polynomial `sFn`), `AgnosticResLowerBoundGen EF sFn` is
unconditionally inhabited without Vertex Cover or Cook–Pitassi via `if decideCNF F then [] else
gridTseitinCNF m hm`. -/
theorem aadk25_unclocked_agnosticGen_collapses_subexp (EF : AbstractCRSystem) (sFn : Nat → Nat)
    (hsub : ∃ m : Nat, 2 ≤ m ∧ 2 * sFn (grid4NumE m) + 1 < 2 ^ (m ^ 2 / 4096)) :
    Nonempty (AgnosticResLowerBoundGen EF sFn) := by
  classical
  obtain ⟨m, hm, hgap⟩ := hsub
  let N := grid4NumE m
  let hardCNF : CNF N := gridTseitinCNF m hm
  let satCNF : CNF N := []
  let targetFn : ∀ {n : Nat}, CNF n → CNF N := fun F =>
    if decideCNF F then satCNF else hardCNF
  have hequisat : ∀ {n : Nat} (F : CNF n),
      (∃ α : Assignment n, CNF.eval F α = true) ↔
        (∃ β : Assignment N, CNF.eval (targetFn F) β = true) := by
    intro n F
    cases hdec : decideCNF F with
    | true =>
        have htf : targetFn F = satCNF := by dsimp only [targetFn]; rw [hdec]; rfl
        rw [htf]
        exact ⟨fun _ => ⟨fun _ => false, rfl⟩, fun _ => (decideCNF_eq_true_iff F).mp hdec⟩
    | false =>
        have htf : targetFn F = hardCNF := by dsimp only [targetFn]; rw [hdec]; rfl
        rw [htf]
        constructor
        · intro hs
          have ht := (decideCNF_eq_true_iff F).mpr hs
          rw [hdec] at ht; cases ht
        · rintro ⟨β, hβ⟩
          dsimp only [hardCNF] at hβ
          have hu := (gridTseitin_unsat m hm).1 β
          exact Bool.noConfusion (hβ.symm.trans hu)
  have href_unsat : ∀ {n : Nat} (F : CNF n),
      CNF.Unsatisfiable (aadkRefCNF (targetFn F) (sFn N)) := by
    intro n F
    have hlift : ∀ (G : CNF N), (G = satCNF ∨ G = hardCNF) →
        CNF.Unsatisfiable (aadkRefCNF G (sFn N)) := by
      rintro G (rfl | rfl)
      · exact aadkRefCNF_unsat_of_sat satCNF (sFn N) (fun _ => false) rfl
      · exact aadkRefCNF_gridTseitin_unsat hm hgap
    apply hlift (targetFn F)
    cases hdec : decideCNF F with
    | true => left; dsimp only [targetFn]; rw [hdec]; rfl
    | false => right; dsimp only [targetFn]; rw [hdec]; rfl
  exact ⟨{
    targetVars := fun _ _ => N
    target := fun F => targetFn F
    equisat := fun F => hequisat F
    proof := fun F => (EF.complete (T := .ref (targetFn F) (sFn N)) (href_unsat F)).choose
    proof_valid := fun F => (EF.complete (T := .ref (targetFn F) (sFn N)) (href_unsat F)).choose_spec
  }⟩

/-- Corollary: `AgnosticResLowerBoundGen EF sFn` collapses unconditionally for EVERY polynomial
threshold `sFn` (`∃ C d, ∀ N, sFn N ≤ C * (N + 1) ^ d`). -/
theorem aadk25_unclocked_agnosticGen_collapses_poly (EF : AbstractCRSystem) (sFn : Nat → Nat)
    (hpoly : ∃ C d : Nat, ∀ N : Nat, sFn N ≤ C * (N + 1) ^ d) :
    Nonempty (AgnosticResLowerBoundGen EF sFn) := by
  obtain ⟨C, d, hbd⟩ := hpoly
  obtain ⟨m, hm, _, hlt⟩ := exists_grid_beats_poly C d 2
  refine aadk25_unclocked_agnosticGen_collapses_subexp EF sFn ⟨m, hm, ?_⟩
  have h1 := hbd (grid4NumE m)
  omega

/-- **Hidden Co-Defect 4 Refutation (Proposition 5.10 Part 3 Vacuity):**
The conclusion of `aadk25_prop_5_10_qStar_and_conjectures.2.2` holds unconditionally from
`S.Simulates EF` alone—WITHOUT any `PAPDecider S sFn` and EVEN FOR SATISFIABLE `F`! -/
theorem aadk25_prop_5_10_part3_ignores_papDecider {EF S : AbstractCRSystem} {sFn : Nat → Nat}
    (G : AgnosticResLowerBoundGen EF sFn) (hsim : S.Simulates EF) :
    ∃ c k : Nat, ∀ {n : Nat} (F : CNF n),
      ∃ π : S.Proof, S.provesUnsat (.ref (G.target F) (sFn (G.targetVars n F.length))) π ∧
        S.proofSize π ≤ c * ((TaggedCNF.ref (G.target F) (sFn (G.targetVars n F.length))).instSize +
          EF.proofSize (G.proof F)) ^ k := by
  obtain ⟨c, k, h⟩ := hsim
  exact ⟨c, k, fun F => h _ (G.proof F) (G.proof_valid F)⟩

/-- **Hidden Co-Defect 5 Refutation (Theorem 8.2 `hAutoRef` & Proposition 3.6 `auto` Vacuity):**
1. Theorem 8.2's premise `hAutoRef` holds unconditionally for EVERY `AbstractCRSystem EF` by
   `EF.complete`.
2. Proposition 3.6's unclocked `auto` premise holds unconditionally for EVERY `AbstractCRSystem Q`
   and EVERY `sFn`.
3. Proposition 3.6's unclocked `satDec` conclusion holds unconditionally with zero hypotheses! -/
theorem aadk25_thm_8_2_and_prop_3_6_premises_and_conclusions_vacuous
    (Q : AbstractCRSystem) (sFn : Nat → Nat) :
    (∀ (W : EFExtractionWitness Q) {n : Nat} (F : CNF n),
      CNF.Unsatisfiable (aadkRefCNF F (W.sFn n)) →
      ∃ p : Q.Proof, Q.provesUnsat (.ref F (W.sFn n)) p) ∧
    (∃ auto : ∀ {n : Nat}, CNF n → Option Q.Proof,
      (∀ {n : Nat} (F : CNF n), (∃ α : Assignment n, CNF.eval F α = true) →
        ∃ π : Q.Proof, auto F = some π ∧ Q.provesUnsat (.ref F (sFn n)) π) ∧
      (∀ {n : Nat} (F : CNF n) (π : Q.Proof), auto F = some π →
        Q.provesUnsat (.ref F (sFn n)) π)) ∧
    (∃ satDec : ∀ {n : Nat}, CNF n → Bool,
      ∀ {n : Nat} (F : CNF n), satDec F = true ↔ ∃ α : Assignment n, CNF.eval F α = true) := by
  classical
  refine ⟨fun W {n} F hu => Q.complete (T := .ref F (W.sFn n)) hu, ?_, ⟨decideCNF, decideCNF_eq_true_iff⟩⟩
  refine ⟨fun {n} F =>
    if h : ∃ α, CNF.eval F α = true then
      some (Q.complete (T := .ref F (sFn n)) (aadkRefCNF_unsat_of_sat F (sFn n) h.choose h.choose_spec)).choose
    else none, ?_, ?_⟩
  · intro n F hsat
    simp only [hsat, ↓reduceDIte]
    exact ⟨_, rfl, (Q.complete (T := .ref F (sFn n))
      (aadkRefCNF_unsat_of_sat F (sFn n) hsat.choose hsat.choose_spec)).choose_spec⟩
  · intro n F π hsome
    by_cases hsat : ∃ α, CNF.eval F α = true
    · simp only [hsat, ↓reduceDIte, Option.some.injEq] at hsome
      subst hsome
      exact (Q.complete (T := .ref F (sFn n))
        (aadkRefCNF_unsat_of_sat F (sFn n) hsat.choose hsat.choose_spec)).choose_spec
    · simp only [hsat, ↓reduceDIte] at hsome
      cases hsome

/-- **Hidden Co-Defect 6 Refutation (Collapsed Unclocked Theorems 9.8–9.11):**
The unclocked `SystemAutomatableOn` / `SystemWeaklyAutomatableOn` implications in Theorems 9.8,
9.9 (part 1), 9.10 (part 2), and Corollary 9.11 hold unconditionally as `True ∧ True` for EVERY
`AbstractCRSystem S` (with zero `ReasonablyStrongSystem` or Atserias–Bonet hypotheses). -/
theorem aadk25_unclocked_theorems_9_8_to_9_11_vacuous (S : AbstractCRSystem) :
    (SystemAutomatableOn S (fun _ => True) ↔ SystemAutomatableOn S (fun ψ => IsRefFormula ψ)) ∧
    (SystemWeaklyAutomatableOn S (fun _ => True) ↔
      SystemWeaklyAutomatableOn S (fun ψ => IsRefFormula ψ)) :=
  ⟨⟨fun _ => aadk25_unclocked_systemAutomatableOn_collapses_all S _,
    fun _ => aadk25_unclocked_systemAutomatableOn_collapses_all S _⟩,
   ⟨fun _ => aadk25_unclocked_systemWeaklyAutomatableOn_collapses_all S _,
    fun _ => aadk25_unclocked_systemWeaklyAutomatableOn_collapses_all S _⟩⟩

end UnclockedRefutations

/-! ## Section 2: Uniform Clocked `BinaryMachine` Proof-Analysis Carrier Kernel -/

section ClockedProofAnalysisKernel

/-- Canonical binary encoding of a `TaggedCNF` instance:
- `.plain F` encodes as `pairWord [false] (encodeFormula F.toFormula)`;
- `.ref F s` encodes as `pairWord [true] (pairWord (encodeFormula F.toFormula)
  (encodeFormula (aadkRefCNF F s).toFormula))`. -/
def taggedEnc : TaggedCNF → BWord
  | .plain F => pairWord [false] (encodeFormula F.toFormula)
  | .ref F s =>
      pairWord [true] (pairWord (encodeFormula F.toFormula)
        (encodeFormula (aadkRefCNF F s).toFormula))

/-- Total Boolean unsatisfiability language on tagged binary words:
- `pairWord [false] xF` holds iff `coSatWord xF = true`;
- `pairWord [true] (pairWord xF xRef)` holds iff `coSatWord xRef = true`;
- malformed words evaluate to `false`. -/
def taggedUnsatWord (z : BWord) : Bool :=
  match unpackPairProof z with
  | none => false
  | some (tag, body) =>
      if tag == [false] then coSatWord body
      else if tag == [true] then
        match unpackPairProof body with
        | none => false
        | some (_, xRef) => coSatWord xRef
      else false

/-- `taggedUnsatWord` on a plain tagged word `pairWord [false] x` is identically `coSatWord x`. -/
@[simp] theorem taggedUnsatWord_plainWord (x : BWord) :
    taggedUnsatWord (pairWord [false] x) = coSatWord x := by
  dsimp only [taggedUnsatWord]
  rw [pairWord_eq_pairProof, unpackPairProof_pairProof]
  simp

/-- `taggedUnsatWord` on a reflection tagged word `pairWord [true] (pairWord xF xRef)` is
identically `coSatWord xRef`. -/
@[simp] theorem taggedUnsatWord_refWord (xF xRef : BWord) :
    taggedUnsatWord (pairWord [true] (pairWord xF xRef)) = coSatWord xRef := by
  dsimp only [taggedUnsatWord]
  rw [pairWord_eq_pairProof, unpackPairProof_pairProof]
  simp only [beq_iff_eq, List.cons.injEq, Bool.true_eq_false, and_true, ↓reduceIte,
    pairWord_eq_pairProof, unpackPairProof_pairProof]

/-- Exact soundness/completeness equivalence between `coSatWord (encodeFormula F.toFormula)` and
`CNF.Unsatisfiable F`. -/
theorem coSatWord_encodeFormula_cnf_iff {n : Nat} (F : CNF n) :
    coSatWord (encodeFormula F.toFormula) = true ↔ CNF.Unsatisfiable F := by
  rw [coSatWord_eq_true_iff, SATCertificate.satWord_encodeFormula]
  constructor
  · intro hf α
    by_contra hne
    have htr : CNF.eval F α = true := by
      cases h : CNF.eval F α with | false => exact False.elim (hne h) | true => rfl
    have hsat : FiniteSearch.sat F.toFormula = true :=
      (FiniteSearch.sat_iff_satisfiable F.toFormula).mpr ⟨α, (CNF.eval_toFormula F α).trans htr⟩
    rw [hsat] at hf
    cases hf
  · intro hu
    cases hsat : FiniteSearch.sat F.toFormula with
    | false => rfl
    | true =>
        obtain ⟨α, hα⟩ := (FiniteSearch.sat_iff_satisfiable F.toFormula).mp hsat
        have h1 : CNF.eval F α = true := (CNF.eval_toFormula F α).symm.trans hα
        have h2 := hu α
        rw [h1] at h2
        cases h2

/-- `taggedUnsatWord (taggedEnc T) = true` holds if and only if `CNF.Unsatisfiable T.toCNF`. -/
theorem taggedUnsatWord_taggedEnc_iff (T : TaggedCNF) :
    taggedUnsatWord (taggedEnc T) = true ↔ CNF.Unsatisfiable T.toCNF := by
  cases T with
  | plain F =>
      dsimp only [taggedEnc, TaggedCNF.toCNF]
      rw [taggedUnsatWord_plainWord]
      exact coSatWord_encodeFormula_cnf_iff F
  | ref F s =>
      dsimp only [taggedEnc, TaggedCNF.toCNF]
      rw [taggedUnsatWord_refWord]
      exact coSatWord_encodeFormula_cnf_iff (aadkRefCNF F s)

/-- Genuine clocked Cook–Reckhow refutation system over `TaggedCNF` backed by a concrete
polynomial-time `BinaryMachine` verifier for `taggedUnsatWord`. -/
structure ClockedEncodedCRSystem where
  -- Concrete clocked `BinaryMachine` verifier for `taggedUnsatWord`.
  verifier : ClockedVerifierFor taggedUnsatWord

/-- Proof acceptance relation `S.provesUnsat T pf` for a `ClockedEncodedCRSystem`. -/
def ClockedEncodedCRSystem.provesUnsat (S : ClockedEncodedCRSystem) (T : TaggedCNF)
    (pf : BWord) : Prop :=
  S.verifier.accepts (taggedEnc T) pf = true

/-- Soundness of every `ClockedEncodedCRSystem` on `TaggedCNF`. -/
theorem ClockedEncodedCRSystem.sound (S : ClockedEncodedCRSystem) {T : TaggedCNF} {pf : BWord}
    (h : S.provesUnsat T pf) : CNF.Unsatisfiable T.toCNF :=
  (taggedUnsatWord_taggedEnc_iff T).mp (S.verifier.accepts_sound h)

/-- Completeness of every `ClockedEncodedCRSystem` on `TaggedCNF`. -/
theorem ClockedEncodedCRSystem.complete (S : ClockedEncodedCRSystem) {T : TaggedCNF}
    (h : CNF.Unsatisfiable T.toCNF) : ∃ pf : BWord, S.provesUnsat T pf :=
  S.verifier.accepts_complete ((taggedUnsatWord_taggedEnc_iff T).mpr h)

/-- Polynomial proof-size boundedness for a `ClockedEncodedCRSystem`. -/
def ClockedEncodedCRSystem.PolyBounded (S : ClockedEncodedCRSystem) : Prop :=
  PolyBoundedFor S.verifier

/-- Non-uniform polynomial proof-size simulation (`S ≥ Q`) between `ClockedEncodedCRSystem`s. -/
def ClockedEncodedCRSystem.Simulates (S Q : ClockedEncodedCRSystem) : Prop :=
  ∃ c k : Nat, ∀ z pf : BWord, Q.verifier.accepts z pf = true →
    ∃ pf' : BWord, pf'.length ≤ c * (z.length + pf.length + 1) ^ k ∧
      S.verifier.accepts z pf' = true

/-- Genuine clocked polynomial-time `p`-simulation (`S ≥_p Q`) via a concrete `BMPolyTimeFn`
proof translator `f : BWord → BWord`. -/
def ClockedEncodedCRSystem.PSimulates (S Q : ClockedEncodedCRSystem) : Prop :=
  ∃ f : BWord → BWord, BMPolyTimeFn f ∧
    ∀ z pf : BWord, Q.verifier.accepts z pf = true →
      S.verifier.accepts z (f (pairProof z pf)) = true

/-- Reflexivity of `ClockedEncodedCRSystem.PSimulates`. -/
theorem ClockedEncodedCRSystem.pSimulates_refl (S : ClockedEncodedCRSystem) : S.PSimulates S := by
  have hfn : CorePolyTimeFn (fun w => match unpackPairProof w with | none => [] | some p => p.2) :=
    core_unpackPair_snd core_id
  refine ⟨_, (corePolyTimeFn_iff_bmPolyTimeFn _).mp hfn, fun z pf hacc => ?_⟩
  simpa only [unpackPairProof_pairProof] using hacc

/-- Every `ClockedEncodedCRSystem.PSimulates` implies `ClockedEncodedCRSystem.Simulates` (using
the polynomial output-length bound of `BMPolyTimeFn`). -/
theorem ClockedEncodedCRSystem.pSimulates_imp_simulates {S Q : ClockedEncodedCRSystem}
    (hp : S.PSimulates Q) : S.Simulates Q := by
  obtain ⟨f, hf, hcorr⟩ := hp
  obtain ⟨w⟩ := (corePolyTimeFn_iff_bmPolyTimeFn f).mpr hf
  refine ⟨w.coeff * 2 ^ w.deg, w.deg, fun z pf hacc => ⟨f (pairProof z pf), ?_, hcorr z pf hacc⟩⟩
  have hlen := w.toPolyWitness.len_le (pairProof z pf)
  have hle : (pairProof z pf).length + 1 ≤ 2 * (z.length + pf.length + 1) := by
    simp only [pairProof_length]; omega
  have hpow := Nat.pow_le_pow_left hle w.deg
  rw [Nat.mul_pow] at hpow
  calc (f (pairProof z pf)).length
      ≤ w.coeff * ((pairProof z pf).length + 1) ^ w.deg := hlen
    _ ≤ w.coeff * (2 ^ w.deg * (z.length + pf.length + 1) ^ w.deg) :=
        Nat.mul_le_mul_left w.coeff hpow
    _ = (w.coeff * 2 ^ w.deg) * (z.length + pf.length + 1) ^ w.deg := (Nat.mul_assoc _ _ _).symm

/-- Transitivity of `ClockedEncodedCRSystem.PSimulates`. -/
theorem ClockedEncodedCRSystem.pSimulates_trans {S Q R : ClockedEncodedCRSystem}
    (hSQ : S.PSimulates Q) (hQR : Q.PSimulates R) : S.PSimulates R := by
  obtain ⟨f₁, hf₁, hc₁⟩ := hSQ
  obtain ⟨f₂, hf₂, hc₂⟩ := hQR
  have hfst : CorePolyTimeFn (fun w => match unpackPairProof w with | none => [] | some p => p.1) :=
    core_unpackPair_fst core_id
  have h2 : CorePolyTimeFn f₂ := (corePolyTimeFn_iff_bmPolyTimeFn f₂).mpr hf₂
  have h1 : CorePolyTimeFn f₁ := (corePolyTimeFn_iff_bmPolyTimeFn f₁).mpr hf₁
  have hcomp : CorePolyTimeFn (fun w =>
      f₁ (pairProof (match unpackPairProof w with | none => [] | some p => p.1) (f₂ w))) :=
    core_comp h1 (core_pairProof_of hfst h2)
  refine ⟨_, (corePolyTimeFn_iff_bmPolyTimeFn _).mp hcomp, fun z pf hacc => ?_⟩
  simpa only [unpackPairProof_pairProof] using hc₁ z (f₂ (pairProof z pf)) (hc₂ z pf hacc)

/-- **Proof-First Packet Encoding (`papPacketWord` & `papPacket`):**
Locks the proof-first convention `pf ++ x` so that bit `0` of `papPacket F pf` is bit `0` of the
proof `pf` (never colliding with the leading `true` unary-length bit of `pairProof x pf`). -/
def papPacketWord (x pf : BWord) : BWord :=
  pf ++ x

/-- Typed proof-first packet `papPacket F pf := pf ++ encodeFormula F.toFormula`. -/
def papPacket {n : Nat} (F : CNF n) (pf : BWord) : BWord :=
  papPacketWord (encodeFormula F.toFormula) pf

/-- Exact bit-length of `papPacketWord x pf`. -/
@[simp] theorem papPacketWord_length (x pf : BWord) :
    (papPacketWord x pf).length = pf.length + x.length :=
  List.length_append

/-- **Clocked Proof-Analysis Decider (`ClockedPAPDecider`):**
A genuine polynomial-time clocked `BinaryMachine` decider on proof-first packets `papPacket F pf`
deciding satisfiability of `F` on every valid `S`-refutation `pf` of `aadkRefCNF F s` (`sFn n ≤ s`). -/
structure ClockedPAPDecider (S : ClockedEncodedCRSystem) (sFn : Nat → Nat) where
  -- Concrete 3-symbol `BinaryMachine` transition table.
  prog : BinaryMachine.Program
  -- Polynomial clock multiplier.
  c : Nat
  -- Polynomial clock degree.
  k : Nat
  -- Totality of `prog` within `c * (|z| + 1) ^ k` transitions on all binary words.
  total : ∀ z : BWord, ∃ b : Bool,
    BinaryMachine.evaluate prog z (c * (z.length + 1) ^ k) = some b
  -- Exact satisfiability decision on every valid `S`-refutation of `.ref F s` (`sFn n ≤ s`).
  spec : ∀ {n : Nat} (F : CNF n) (pf : BWord) (s : Nat),
    sFn n ≤ s → S.provesUnsat (.ref F s) pf →
    BinaryMachine.evaluate prog (papPacket F pf) (c * ((papPacket F pf).length + 1) ^ k) =
      some (FiniteSearch.sat F.toFormula)

/-- Downward closure of `ClockedPAPDecider` under clocked `PSimulates` (`S ≥_p Q`). -/
theorem clockedPAPDecider_of_pSimulates {S Q : ClockedEncodedCRSystem} {sFn : Nat → Nat}
    (hsim : S.PSimulates Q) (hS : ClockedPAPDecider S sFn)
    (hrefMap : BWord → BWord) (hRefPoly : BMPolyTimeFn hrefMap)
    (hRefEq : ∀ {n : Nat} (F : CNF n),
      hrefMap (encodeFormula F.toFormula) =
        encodeFormula (aadkRefCNF F (sFn n)).toFormula) :
    ∃ (prog : BinaryMachine.Program) (c k : Nat),
      (∀ z : BWord, ∃ b : Bool, BinaryMachine.evaluate prog z (c * (z.length + 1) ^ k) = some b) ∧
      ∀ {n : Nat} (F : CNF n) (pf : BWord),
        Q.provesUnsat (.ref F (sFn n)) pf →
        BinaryMachine.evaluate prog (pairProof (encodeFormula F.toFormula) pf)
          (c * ((pairProof (encodeFormula F.toFormula) pf).length + 1) ^ k) =
          some (FiniteSearch.sat F.toFormula) := by
  obtain ⟨f, hfBM, hcorr⟩ := hsim
  have hfCore : CorePolyTimeFn f := (corePolyTimeFn_iff_bmPolyTimeFn f).mpr hfBM
  have hRefCore : CorePolyTimeFn hrefMap := (corePolyTimeFn_iff_bmPolyTimeFn hrefMap).mpr hRefPoly
  have hx := core_unpackPair_fst core_id
  have hpf := core_unpackPair_snd core_id
  have htag := core_pair (core_const [true]) (core_pair hx (core_comp hRefCore hx))
  have hpfS := core_comp hfCore (core_pairProof_of htag hpf)
  have hpkt := core_append hpfS hx
  have hdec := core_runTotalBMProgBool hS.total hpkt
  obtain ⟨prog, c, k, hprog⟩ := corePolyTimeFn_bool_to_inP hdec
  refine ⟨prog, c, k, fun z => ⟨_, hprog z⟩, fun {n} F pf hpfQ => ?_⟩
  have hstep := hprog (pairProof (encodeFormula F.toFormula) pf)
  dsimp only at hstep
  simp only [unpackPairProof_pairProof] at hstep
  rw [hRefEq F] at hstep
  have haccS : S.provesUnsat (.ref F (sFn n))
      (f (pairProof (taggedEnc (.ref F (sFn n))) pf)) :=
    hcorr (taggedEnc (.ref F (sFn n))) pf hpfQ
  have hSsp := hS.spec F _ (sFn n) (Nat.le_refl _) haccS
  dsimp only [papPacket, papPacketWord, taggedEnc] at hSsp ⊢
  rw [hstep, hSsp]
  cases FiniteSearch.sat F.toFormula <;> rfl

/-- **Clocked Extended-Frege Extraction Witness (`ClockedEFExtractionWitness`):**
Given a proof-first packet `papPacket F pf` where `pf` is an `EF`-refutation of `.ref F (sFn n)`
(`500 * n ^ 3 ≤ sFn n`), a clocked `BinaryMachine` transducer outputs:
- `true :: bits` with `bits.length = n` and `CNF.eval F (fun i => bits.getD i.val false) = true`
  whenever `F` is satisfiable;
- `[false]` whenever `F` is unsatisfiable. -/
structure ClockedEFExtractionWitness (EF : ClockedEncodedCRSystem) where
  -- Polynomial size schedule `sFn n ≥ 500 * n ^ 3`.
  sFn : Nat → Nat
  -- Cubic lower bound matching Theorem 4.6 / Section 8.
  sFn_ge : ∀ n : Nat, 500 * n ^ 3 ≤ sFn n
  -- Concrete 3-symbol `BinaryMachine` transducer.
  prog : BinaryMachine.Program
  -- Polynomial clock multiplier.
  c : Nat
  -- Polynomial clock degree.
  k : Nat
  -- Clocked soundness & completeness of assignment extraction on valid `EF`-refutations.
  extract_spec : ∀ {n : Nat} (F : CNF n) (pf : BWord),
    EF.provesUnsat (.ref F (sFn n)) pf →
    ∃ out : BWord,
      evalTransducer prog (papPacket F pf) (c * ((papPacket F pf).length + 1) ^ k) = some out ∧
      ((∃ α : Assignment n, CNF.eval F α = true) →
        ∃ bits : BWord, out = true :: bits ∧ bits.length = n ∧
          CNF.eval F (fun i => bits.getD i.val false) = true) ∧
      (CNF.Unsatisfiable F → out = [false])

/-- Domain predicate selecting all binary formula words. -/
def AllFormulaWords : BWord → Prop := fun _ => True

/-- Domain predicate selecting canonical encodings of `aadkRefCNF F s` reflection formulas. -/
def IsRefFormulaWord (x : BWord) : Prop :=
  ∃ (n : Nat) (F : CNF n) (s : Nat), x = encodeFormula (aadkRefCNF F s).toFormula

/-- **Clocked Automatability on a Formula Domain (`ClockedSystemAutomatableOn`):**
A concrete clocked `BinaryMachine` transducer `prog` outputs a valid `S`-refutation of
`pairWord [false] x` in time `c * (|x| + |pfOpt| + 1) ^ k` whenever `Dom x` holds and `pfOpt` is
any `S`-refutation of `pairWord [false] x`. -/
def ClockedSystemAutomatableOn (S : ClockedEncodedCRSystem) (Dom : BWord → Prop) : Prop :=
  ∃ (prog : BinaryMachine.Program) (c k : Nat),
    ∀ x pfOpt : BWord, Dom x → S.verifier.accepts (pairWord [false] x) pfOpt = true →
      ∃ pf : BWord, S.verifier.accepts (pairWord [false] x) pf = true ∧
        evalTransducer prog x (c * (x.length + pfOpt.length + 1) ^ k) = some pf

/-- **Clocked Size-Bounded Automatability on a Formula Domain (`ClockedSystemBoundedAutomatableOn`):**
Given `pairProof x u`, outputs a valid `S`-refutation of `pairWord [false] x` in time polynomial in
`|x| + |u|` whenever `Dom x` and `x` admits an `S`-refutation of length `≤ |u|`. -/
def ClockedSystemBoundedAutomatableOn (S : ClockedEncodedCRSystem) (Dom : BWord → Prop) : Prop :=
  ∃ (prog : BinaryMachine.Program) (c k : Nat),
    ∀ x pfOpt u : BWord, Dom x → pfOpt.length ≤ u.length →
      S.verifier.accepts (pairWord [false] x) pfOpt = true →
      ∃ pf : BWord, S.verifier.accepts (pairWord [false] x) pf = true ∧
        evalTransducer prog (pairProof x u) (c * (x.length + u.length + 1) ^ k) = some pf

/-- **Clocked Weak Automatability on a Formula Domain (`ClockedSystemWeaklyAutomatableOn`):**
Some `ClockedEncodedCRSystem Q` and clocked `BinaryMachine` transducer `prog` output a valid
`Q`-refutation of `pairWord [false] x` in time polynomial in `|x| + |pfOpt|` whenever `Dom x` and
`pfOpt` is any `S`-refutation of `pairWord [false] x`. -/
def ClockedSystemWeaklyAutomatableOn (S : ClockedEncodedCRSystem) (Dom : BWord → Prop) : Prop :=
  ∃ (Q : ClockedEncodedCRSystem) (prog : BinaryMachine.Program) (c k : Nat),
    ∀ x pfOpt : BWord, Dom x → S.verifier.accepts (pairWord [false] x) pfOpt = true →
      ∃ pfQ : BWord, Q.verifier.accepts (pairWord [false] x) pfQ = true ∧
        evalTransducer prog x (c * (x.length + pfOpt.length + 1) ^ k) = some pfQ

/-- **Clocked Agnostic Resolution Lower-Bound Proof Generator (`ClockedAgnosticResLowerBoundGen`):**
Replaces unclocked `AgnosticResLowerBoundGen` with genuine clocked `BMPolyTimeFn` word transducers
`genTarget`, `genTargetRef`, and `genProof`, enforcing both polynomial-time computability and
polynomial `EF`-proof size on every canonical CNF instance. -/
structure ClockedAgnosticResLowerBoundGen (EF : ClockedEncodedCRSystem) (sFn : Nat → Nat) where
  -- Target variable count `targetVars n m`.
  targetVars : Nat → Nat → Nat
  -- Semantic target CNF map `F ↦ target F`.
  target : ∀ {n : Nat} (F : CNF n), CNF (targetVars n F.length)
  -- Equisatisfiability `F ∈ SAT ↔ target F ∈ SAT`.
  equisat : ∀ {n : Nat} (F : CNF n),
    (∃ α : Assignment n, CNF.eval F α = true) ↔
      (∃ β : Assignment (targetVars n F.length), CNF.eval (target F) β = true)
  -- Clocked word transducer mapping `encodeFormula F.toFormula ↦ encodeFormula (target F).toFormula`.
  genTarget : BWord → BWord
  -- Polynomial-time computability of `genTarget`.
  genTarget_poly : BMPolyTimeFn genTarget
  -- Exact agreement of `genTarget` on canonical CNF encodings.
  genTarget_eq : ∀ {n : Nat} (F : CNF n),
    genTarget (encodeFormula F.toFormula) = encodeFormula (target F).toFormula
  -- Clocked word transducer mapping `encodeFormula F.toFormula` to the reflection formula
  -- `encodeFormula (aadkRefCNF (target F) (sFn (targetVars n F.length))).toFormula`.
  genTargetRef : BWord → BWord
  -- Polynomial-time computability of `genTargetRef`.
  genTargetRef_poly : BMPolyTimeFn genTargetRef
  -- Exact agreement of `genTargetRef` on canonical CNF encodings.
  genTargetRef_eq : ∀ {n : Nat} (F : CNF n),
    genTargetRef (encodeFormula F.toFormula) =
      encodeFormula (aadkRefCNF (target F) (sFn (targetVars n F.length))).toFormula
  -- Clocked word transducer producing an `EF`-refutation of `.ref (target F) (sFn ...)`.
  genProof : BWord → BWord
  -- Polynomial-time computability of `genProof` (automatically bounding `|genProof x| ≤ poly(|x|)`).
  genProof_poly : BMPolyTimeFn genProof
  -- Soundness of generated `EF`-refutations on every canonical CNF encoding.
  genProof_valid : ∀ {n : Nat} (F : CNF n),
    EF.provesUnsat (.ref (target F) (sFn (targetVars n F.length)))
      (genProof (encodeFormula F.toFormula))

/-! ### Constructive Lifts: `ofCookReckhowVerifier`, `clockedDagResCRSystem`, & `clockedQStarCRSystem` -/

private theorem decide_eq_some_true_eq_beq (o : Option Bool) :
    decide (o = some true) = (o == some true) := by
  cases o with
  | none => rfl
  | some b => cases b <;> rfl

/-- Raw Boolean predicate underlying `ofCookReckhowVerifier V`. -/
private def ofCookReckhowPred (V : CookReckhowVerifier) (w : BWord) : Bool :=
  match unpackPairProof w with
  | none => false
  | some (z, pf) =>
      match unpackPairProof z with
      | none => false
      | some (tag, body) =>
          if tag == [false] then V.accepts body pf
          else if tag == [true] then
            match unpackPairProof body with
            | none => false
            | some (_, xRef) => V.accepts xRef pf
          else false

private theorem core_ofCookReckhowPred (V : CookReckhowVerifier) :
    CorePolyTimeFn (fun w => [ofCookReckhowPred V w]) := by
  have hz := core_unpackPair_fst core_id
  have hpf := core_unpackPair_snd core_id
  have hok := core_unpackPair_ok core_id
  have htag := core_unpackPair_fst hz
  have hbody := core_unpackPair_snd hz
  have hokZ := core_unpackPair_ok hz
  have hxRef := core_unpackPair_snd hbody
  have hokB := core_unpackPair_ok hbody
  have hVplain := core_runTotalBMProgBool V.total (core_pairProof_of hbody hpf)
  have hVref := core_runTotalBMProgBool V.total (core_pairProof_of hxRef hpf)
  have hRefBranch := core_ite hokB hVref (core_const [false])
  have hTagBranch := core_ite (core_eq htag (core_const [false])) hVplain
    (core_ite (core_eq htag (core_const [true])) hRefBranch (core_const [false]))
  have hInner := core_ite hokZ hTagBranch (core_const [false])
  refine (core_ite hok hInner (core_const [false])).of_eq fun w => ?_
  dsimp only [ofCookReckhowPred]
  rcases hu : unpackPairProof w with _ | ⟨z, pf⟩
  · simp
  · dsimp only
    rcases huz : unpackPairProof z with _ | ⟨tag, body⟩
    · simp
    · dsimp only
      by_cases ht0 : tag = [false]
      · subst ht0
        simp only [Option.isSome_some, List.head?_cons, beq_self_eq_true, ↓reduceIte,
          ClockedVerifierFor.accepts, pairProof_length]
        congr 1
        exact decide_eq_some_true_eq_beq _
      · by_cases ht1 : tag = [true]
        · subst ht1
          have hne : ([true] == [false]) = false := rfl
          have hsf : (some false == some true) = false := rfl
          simp only [Option.isSome_some, List.head?_cons, hne, hsf, beq_self_eq_true,
            Bool.false_eq_true, ↓reduceIte]
          rcases hub : unpackPairProof body with _ | ⟨xF, xRef⟩
          · simp [hsf]
          · simp only [Option.isSome_some, beq_self_eq_true, ↓reduceIte,
              ClockedVerifierFor.accepts, pairProof_length]
            congr 1
            exact decide_eq_some_true_eq_beq _
        · simp [ht0, ht1]

/-- Lift any live `CookReckhowVerifier V` into a `ClockedEncodedCRSystem` preserving raw proof words
`pf` verbatim on both `.plain` and `.ref` tagged formulas. -/
noncomputable def ofCookReckhowVerifier (V : CookReckhowVerifier) : ClockedEncodedCRSystem :=
  let hP := corePolyTimeFn_bool_to_inP (core_ofCookReckhowPred V)
  { verifier :=
      { prog := hP.choose
        c := hP.choose_spec.choose
        k := hP.choose_spec.choose_spec.choose
        total := fun w => ⟨_, hP.choose_spec.choose_spec.choose_spec w⟩
        sound := fun z pf hev => by
          have hspec := hP.choose_spec.choose_spec.choose_spec (pairProof z pf)
          rw [hspec] at hev
          injection hev with ht
          dsimp only [ofCookReckhowPred, taggedUnsatWord] at ht ⊢
          rw [unpackPairProof_pairProof] at ht
          dsimp only at ht
          rcases huz : unpackPairProof z with _ | ⟨tag, body⟩
          · rw [huz] at ht; cases ht
          · rw [huz] at ht
            dsimp only at ht ⊢
            by_cases h0 : (tag == [false]) = true
            · simp only [h0, ↓reduceIte] at ht ⊢
              exact V.accepts_sound ht
            · simp only [h0, Bool.false_eq_true, ↓reduceIte] at ht ⊢
              by_cases h1 : (tag == [true]) = true
              · simp only [h1, ↓reduceIte] at ht ⊢
                rcases hub : unpackPairProof body with _ | ⟨xF, xRef⟩
                · rw [hub] at ht; cases ht
                · rw [hub] at ht; exact V.accepts_sound ht
              · simp only [h1, Bool.false_eq_true, ↓reduceIte] at ht
        complete := fun z hz => by
          dsimp only [taggedUnsatWord] at hz
          rcases huz : unpackPairProof z with _ | ⟨tag, body⟩
          · rw [huz] at hz; cases hz
          · rw [huz] at hz
            dsimp only at hz
            by_cases h0 : (tag == [false]) = true
            · simp only [h0, ↓reduceIte] at hz
              obtain ⟨pf, hpf⟩ := V.accepts_complete hz
              refine ⟨pf, ?_⟩
              have hspec := hP.choose_spec.choose_spec.choose_spec (pairProof z pf)
              rw [hspec]
              dsimp only [ofCookReckhowPred]
              rw [unpackPairProof_pairProof]
              dsimp only
              rw [huz]
              simp [h0, hpf]
            · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hz
              by_cases h1 : (tag == [true]) = true
              · simp only [h1, ↓reduceIte] at hz
                rcases hub : unpackPairProof body with _ | ⟨xF, xRef⟩
                · rw [hub] at hz; cases hz
                · rw [hub] at hz
                  obtain ⟨pf, hpf⟩ := V.accepts_complete hz
                  refine ⟨pf, ?_⟩
                  have hspec := hP.choose_spec.choose_spec.choose_spec (pairProof z pf)
                  rw [hspec]
                  dsimp only [ofCookReckhowPred]
                  rw [unpackPairProof_pairProof]
                  dsimp only
                  rw [huz]
                  simp [h0, h1, hub, hpf]
              · simp [h1] at hz } }

/-- Exact acceptance characterization of `ofCookReckhowVerifier V` on plain tagged words
`pairWord [false] x`. -/
@[simp] theorem ofCookReckhowVerifier_accepts_plainWord (V : CookReckhowVerifier) (x pf : BWord) :
    (ofCookReckhowVerifier V).verifier.accepts (pairWord [false] x) pf = true ↔
      V.accepts x pf = true := by
  rw [ClockedVerifierFor.accepts_eq_true_iff]
  dsimp only [ofCookReckhowVerifier]
  set hP := corePolyTimeFn_bool_to_inP (core_ofCookReckhowPred V)
  have hspec := hP.choose_spec.choose_spec.choose_spec (pairProof (pairWord [false] x) pf)
  rw [hspec]
  dsimp only [ofCookReckhowPred]
  simp only [Option.some.injEq, unpackPairProof_pairProof, pairWord_eq_pairProof,
    beq_self_eq_true, ↓reduceIte]

/-- Exact acceptance characterization of `ofCookReckhowVerifier V` on reflection tagged words
`pairWord [true] (pairWord xF xRef)`. -/
@[simp] theorem ofCookReckhowVerifier_accepts_refWord (V : CookReckhowVerifier)
    (xF xRef pf : BWord) :
    (ofCookReckhowVerifier V).verifier.accepts (pairWord [true] (pairWord xF xRef)) pf = true ↔
      V.accepts xRef pf = true := by
  rw [ClockedVerifierFor.accepts_eq_true_iff]
  dsimp only [ofCookReckhowVerifier]
  set hP := corePolyTimeFn_bool_to_inP (core_ofCookReckhowPred V)
  have hspec := hP.choose_spec.choose_spec.choose_spec
    (pairProof (pairWord [true] (pairWord xF xRef)) pf)
  rw [hspec]
  dsimp only [ofCookReckhowPred]
  simp only [Option.some.injEq, unpackPairProof_pairProof, pairWord_eq_pairProof,
    beq_iff_eq, List.cons.injEq, Bool.true_eq_false, and_true, ↓reduceIte]

/-- `ofCookReckhowVerifier V` preserves raw proofs on `.plain F`. -/
theorem ofCookReckhowVerifier_provesUnsat_plain (V : CookReckhowVerifier) {n : Nat} (F : CNF n)
    (pf : BWord) :
    (ofCookReckhowVerifier V).provesUnsat (.plain F) pf ↔
      V.accepts (encodeFormula F.toFormula) pf = true :=
  ofCookReckhowVerifier_accepts_plainWord V (encodeFormula F.toFormula) pf

/-- `ofCookReckhowVerifier V` preserves raw proofs on `.ref F s`. -/
theorem ofCookReckhowVerifier_provesUnsat_ref (V : CookReckhowVerifier) {n : Nat} (F : CNF n)
    (s : Nat) (pf : BWord) :
    (ofCookReckhowVerifier V).provesUnsat (.ref F s) pf ↔
      V.accepts (encodeFormula (aadkRefCNF F s).toFormula) pf = true :=
  ofCookReckhowVerifier_accepts_refWord V (encodeFormula F.toFormula)
    (encodeFormula (aadkRefCNF F s).toFormula) pf

/-- Concrete clocked DAG Resolution `ClockedEncodedCRSystem` backed by live `dagResVerifier`. -/
noncomputable def clockedDagResCRSystem : ClockedEncodedCRSystem :=
  ofCookReckhowVerifier dagResVerifier

/-- Raw Boolean predicate underlying `ClockedEncodedCRSystem.toCookReckhowVerifier`. -/
private def toCookReckhowPred (S : ClockedEncodedCRSystem) (w : BWord) : Bool :=
  match unpackPairProof w with
  | none => false
  | some (x, pf) => S.verifier.accepts (pairWord [false] x) pf

private theorem core_toCookReckhowPred (S : ClockedEncodedCRSystem) :
    CorePolyTimeFn (fun w => [toCookReckhowPred S w]) := by
  have hx := core_unpackPair_fst core_id
  have hpf := core_unpackPair_snd core_id
  have hok := core_unpackPair_ok core_id
  have hz := core_pair (core_const [false]) hx
  have hS := core_runTotalBMProgBool S.verifier.total (core_pairProof_of hz hpf)
  refine (core_ite hok hS (core_const [false])).of_eq fun w => ?_
  dsimp only [toCookReckhowPred]
  rcases hu : unpackPairProof w with _ | ⟨x, pf⟩
  · simp
  · dsimp only [ClockedVerifierFor.accepts]
    simp only [Option.isSome_some, List.head?_cons, beq_self_eq_true, ↓reduceIte,
      pairProof_length, pairWord_length]
    congr 1
    exact decide_eq_some_true_eq_beq _

/-- Projection from any `ClockedEncodedCRSystem S` to a `CookReckhowVerifier` on plain formulas. -/
noncomputable def ClockedEncodedCRSystem.toCookReckhowVerifier (S : ClockedEncodedCRSystem) :
    CookReckhowVerifier :=
  let hP := corePolyTimeFn_bool_to_inP (core_toCookReckhowPred S)
  { prog := hP.choose
    c := hP.choose_spec.choose
    k := hP.choose_spec.choose_spec.choose
    total := fun w => ⟨_, hP.choose_spec.choose_spec.choose_spec w⟩
    sound := fun x pf hev => by
      have hspec := hP.choose_spec.choose_spec.choose_spec (pairProof x pf)
      rw [hspec] at hev
      injection hev with ht
      dsimp only [toCookReckhowPred] at ht
      rw [unpackPairProof_pairProof] at ht
      simpa only [taggedUnsatWord_plainWord] using S.verifier.accepts_sound ht
    complete := fun x hx => by
      obtain ⟨pf, hpf⟩ := S.verifier.accepts_complete (by rwa [taggedUnsatWord_plainWord])
      refine ⟨pf, ?_⟩
      have hspec := hP.choose_spec.choose_spec.choose_spec (pairProof x pf)
      rw [hspec]
      dsimp only [toCookReckhowPred]
      rw [unpackPairProof_pairProof]
      simp [hpf] }

/-- Exact acceptance identity for `S.toCookReckhowVerifier`. -/
@[simp] theorem ClockedEncodedCRSystem.toCookReckhowVerifier_accepts (S : ClockedEncodedCRSystem)
    (x pf : BWord) :
    S.toCookReckhowVerifier.accepts x pf = true ↔
      S.verifier.accepts (pairWord [false] x) pf = true := by
  rw [ClockedVerifierFor.accepts_eq_true_iff]
  dsimp only [ClockedEncodedCRSystem.toCookReckhowVerifier]
  set hP := corePolyTimeFn_bool_to_inP (core_toCookReckhowPred S)
  have hspec := hP.choose_spec.choose_spec.choose_spec (pairProof x pf)
  rw [hspec]
  dsimp only [toCookReckhowPred]
  simp only [Option.some.injEq, unpackPairProof_pairProof]

/-- Canonical polynomially bounded `ClockedVerifierFor satWord` extracted from live
`OptimalProofSystems.inNP_satWord`. -/
noncomputable def satWitnessVerifier : ClockedVerifierFor satWord :=
  (OptimalProofSystems.inNP_imp_exists_polyBounded_verifier OptimalProofSystems.inNP_satWord).choose

/-- `satWitnessVerifier` is polynomially bounded (`PolyBoundedFor satWitnessVerifier`). -/
theorem satWitnessVerifier_polyBounded : PolyBoundedFor satWitnessVerifier :=
  (OptimalProofSystems.inNP_imp_exists_polyBounded_verifier
    OptimalProofSystems.inNP_satWord).choose_spec

-- Raw Boolean predicate underlying `clockedQStarVerifier Q`.
private noncomputable def clockedQStarPred (Q : CookReckhowVerifier) (pkt : BWord) : Bool :=
  match unpackPairProof pkt with
  | none => false
  | some (z, pf) =>
      match unpackPairProof z with
      | none => false
      | some (tag, body) =>
          match pf with
          | [] => false
          | b :: rest =>
              if tag == [false] then
                (!b) && Q.accepts body rest
              else if tag == [true] then
                match unpackPairProof body, unpackPairProof rest with
                | some (xF, xRef), some (p1, p2) =>
                    if b then satWitnessVerifier.accepts xF p1 && Q.accepts xRef p2
                    else Q.accepts xF p1 && Q.accepts xRef p2
                | _, _ => false
              else false

private theorem core_clockedQStarPred (Q : CookReckhowVerifier) :
    CorePolyTimeFn (fun pkt => [clockedQStarPred Q pkt]) := by
  have hz := core_unpackPair_fst core_id
  have hpf := core_unpackPair_snd core_id
  have hok := core_unpackPair_ok core_id
  have htag := core_unpackPair_fst hz
  have hbody := core_unpackPair_snd hz
  have hokZ := core_unpackPair_ok hz
  have hnilPf := core_isNil_of hpf
  have hb := core_headBit_of hpf
  have hrest := core_tailW_of hpf
  have hxF := core_unpackPair_fst hbody
  have hxRef := core_unpackPair_snd hbody
  have hokB := core_unpackPair_ok hbody
  have hp1 := core_unpackPair_fst hrest
  have hp2 := core_unpackPair_snd hrest
  have hokR := core_unpackPair_ok hrest
  have hQplain := core_runTotalBMProgBool Q.total (core_pairProof_of hbody hrest)
  have hVsat := core_runTotalBMProgBool satWitnessVerifier.total (core_pairProof_of hxF hp1)
  have hQ1 := core_runTotalBMProgBool Q.total (core_pairProof_of hxF hp1)
  have hQ2 := core_runTotalBMProgBool Q.total (core_pairProof_of hxRef hp2)
  have hPlainBranch := core_ite hb (core_const [false]) hQplain
  have hSatBranch := core_ite hVsat hQ2 (core_const [false])
  have hUnsatBranch := core_ite hQ1 hQ2 (core_const [false])
  have hRefBoth := core_ite hb hSatBranch hUnsatBranch
  have hRefBranch := core_ite hokB (core_ite hokR hRefBoth (core_const [false])) (core_const [false])
  have hTagBranch := core_ite (core_eq htag (core_const [false])) hPlainBranch
    (core_ite (core_eq htag (core_const [true])) hRefBranch (core_const [false]))
  have hNonNil := core_ite hnilPf (core_const [false]) hTagBranch
  have hInner := core_ite hokZ hNonNil (core_const [false])
  refine (core_ite hok hInner (core_const [false])).of_eq fun pkt => ?_
  dsimp only [clockedQStarPred]
  rcases hu : unpackPairProof pkt with _ | ⟨z, pf⟩
  · simp
  · dsimp only
    rcases huz : unpackPairProof z with _ | ⟨tag, body⟩
    · simp
    · dsimp only
      cases pf with
      | nil => simp
      | cons b rest =>
          dsimp only
          have hsf : (some false == some true) = false := rfl
          by_cases ht0 : tag = [false]
          · subst ht0
            cases b
            · simp only [Option.isSome_some, List.isEmpty_cons, List.head?_cons, hsf,
                beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and,
                List.tail_cons, ClockedVerifierFor.accepts, pairProof_length]
              congr 1
              exact decide_eq_some_true_eq_beq _
            · simp [hsf]
          · by_cases ht1 : tag = [true]
            · subst ht1
              have hne : ([true] == [false]) = false := rfl
              simp only [Option.isSome_some, List.isEmpty_cons, List.head?_cons, hne, hsf,
                beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
              have hur_cases : unpackPairProof rest = none ∨
                  ∃ p1 p2, unpackPairProof rest = some (p1, p2) := by
                cases unpackPairProof rest with
                | none => exact Or.inl rfl
                | some p => exact Or.inr ⟨p.1, p.2, rfl⟩
              rcases hub : unpackPairProof body with _ | ⟨xF, xRef⟩
              · simp [hsf]
              · rcases hur_cases with hur | ⟨p1, p2, hur⟩
                · simp [hur, hsf]
                · cases b
                  · simp only [hur, Option.isSome_some, hsf, beq_self_eq_true,
                      Bool.false_eq_true, ↓reduceIte, ClockedVerifierFor.accepts, pairProof_length]
                    rw [decide_eq_some_true_eq_beq, decide_eq_some_true_eq_beq]
                    cases (evaluate Q.prog (pairProof xF p1)
                      (Q.c * (2 * xF.length + p1.length + 1 + 1) ^ Q.k) == some true) <;>
                      simp [hsf]
                  · simp only [hur, Option.isSome_some, beq_self_eq_true,
                      ↓reduceIte, ClockedVerifierFor.accepts, pairProof_length]
                    rw [decide_eq_some_true_eq_beq, decide_eq_some_true_eq_beq]
                    cases (evaluate satWitnessVerifier.prog (pairProof xF p1)
                      (satWitnessVerifier.c * (2 * xF.length + p1.length + 1 + 1) ^
                        satWitnessVerifier.k) == some true) <;>
                      simp [hsf]
            · cases b <;> simp [ht0, ht1, hsf]

/-- **Constructive Clocked `Q★` Verifier (`clockedQStarVerifier`):**
Given any `CookReckhowVerifier Q`, constructs a genuine clocked `ClockedVerifierFor taggedUnsatWord`:
- On `.plain` words `pairWord [false] xF`: accepts `false :: pfF` iff `Q.accepts xF pfF`;
- On `.ref` words `pairWord [true] (pairWord xF xRef)`:
  * accepts `true :: pairWord w pfRef` iff `satWitnessVerifier.accepts xF w` and `Q.accepts xRef pfRef`;
  * accepts `false :: pairWord pfF pfRef` iff `Q.accepts xF pfF` and `Q.accepts xRef pfRef`.
Every accepted proof of a `.ref` formula carries its exact satisfiability bit in bit `0`! -/
noncomputable def clockedQStarVerifier (Q : CookReckhowVerifier) :
    ClockedVerifierFor taggedUnsatWord :=
  let hP := corePolyTimeFn_bool_to_inP (core_clockedQStarPred Q)
  { prog := hP.choose
    c := hP.choose_spec.choose
    k := hP.choose_spec.choose_spec.choose
    total := fun w => ⟨_, hP.choose_spec.choose_spec.choose_spec w⟩
    sound := fun z pf hev => by
      have hspec := hP.choose_spec.choose_spec.choose_spec (pairProof z pf)
      rw [hspec] at hev
      injection hev with ht
      dsimp only [clockedQStarPred, taggedUnsatWord] at ht ⊢
      rw [unpackPairProof_pairProof] at ht
      dsimp only at ht
      rcases huz : unpackPairProof z with _ | ⟨tag, body⟩
      · rw [huz] at ht; cases ht
      · rw [huz] at ht
        dsimp only at ht ⊢
        cases pf with
        | nil => cases ht
        | cons b rest =>
            dsimp only at ht
            by_cases h0 : (tag == [false]) = true
            · simp only [h0, ↓reduceIte, Bool.and_eq_true] at ht ⊢
              exact Q.accepts_sound ht.2
            · simp only [h0, Bool.false_eq_true, ↓reduceIte] at ht ⊢
              by_cases h1 : (tag == [true]) = true
              · simp only [h1, ↓reduceIte] at ht ⊢
                rcases hub : unpackPairProof body with _ | ⟨xF, xRef⟩
                · rw [hub] at ht; cases ht
                · rw [hub] at ht
                  rcases hur : unpackPairProof rest with _ | ⟨p1, p2⟩
                  · rw [hur] at ht; cases ht
                  · rw [hur] at ht
                    cases b
                    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at ht
                      exact Q.accepts_sound ht.2
                    · simp only [↓reduceIte, Bool.and_eq_true] at ht
                      exact Q.accepts_sound ht.2
              · simp only [h1, Bool.false_eq_true, ↓reduceIte] at ht
    complete := fun z hz => by
      dsimp only [taggedUnsatWord] at hz
      rcases huz : unpackPairProof z with _ | ⟨tag, body⟩
      · rw [huz] at hz; cases hz
      · rw [huz] at hz
        dsimp only at hz
        by_cases h0 : (tag == [false]) = true
        · simp only [h0, ↓reduceIte] at hz
          obtain ⟨pfF, hpfF⟩ := Q.accepts_complete hz
          refine ⟨false :: pfF, ?_⟩
          have hspec := hP.choose_spec.choose_spec.choose_spec (pairProof z (false :: pfF))
          rw [hspec]
          dsimp only [clockedQStarPred]
          rw [unpackPairProof_pairProof]
          dsimp only
          rw [huz]
          simp [h0, hpfF]
        · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hz
          by_cases h1 : (tag == [true]) = true
          · simp only [h1, ↓reduceIte] at hz
            rcases hub : unpackPairProof body with _ | ⟨xF, xRef⟩
            · rw [hub] at hz; cases hz
            · rw [hub] at hz
              obtain ⟨pfRef, hpfRef⟩ := Q.accepts_complete hz
              cases hsat : satWord xF with
              | true =>
                  obtain ⟨w, hw⟩ := satWitnessVerifier.accepts_complete hsat
                  refine ⟨true :: pairProof w pfRef, ?_⟩
                  have hspec := hP.choose_spec.choose_spec.choose_spec
                    (pairProof z (true :: pairProof w pfRef))
                  rw [hspec]
                  dsimp only [clockedQStarPred]
                  rw [unpackPairProof_pairProof]
                  dsimp only
                  rw [huz]
                  simp [h0, h1, hub, hw, hpfRef]
              | false =>
                  have hcoF : coSatWord xF = true := (coSatWord_eq_true_iff xF).mpr hsat
                  obtain ⟨pfF, hpfF⟩ := Q.accepts_complete hcoF
                  refine ⟨false :: pairProof pfF pfRef, ?_⟩
                  have hspec := hP.choose_spec.choose_spec.choose_spec
                    (pairProof z (false :: pairProof pfF pfRef))
                  rw [hspec]
                  dsimp only [clockedQStarPred]
                  rw [unpackPairProof_pairProof]
                  dsimp only
                  rw [huz]
                  simp [h0, h1, hub, hpfF, hpfRef]
          · simp [h1] at hz }

/-- Constructive clocked `Q★` proof system (`ClockedEncodedCRSystem`). -/
noncomputable def clockedQStarCRSystem (Q : CookReckhowVerifier) : ClockedEncodedCRSystem :=
  ⟨clockedQStarVerifier Q⟩

/-- Exact acceptance characterization of `clockedQStarCRSystem Q` on reflection tagged words:
every accepted proof is non-empty and its leading bit `b` equals `satWord xF`! -/
theorem clockedQStarCRSystem_ref_head_eq_satWord (Q : CookReckhowVerifier)
    (xF xRef pf : BWord)
    (hacc : (clockedQStarCRSystem Q).verifier.accepts (pairWord [true] (pairWord xF xRef)) pf = true) :
    ∃ (b : Bool) (rest : BWord), pf = b :: rest ∧ b = satWord xF := by
  rw [ClockedVerifierFor.accepts_eq_true_iff] at hacc
  dsimp only [clockedQStarCRSystem, clockedQStarVerifier] at hacc
  set hP := corePolyTimeFn_bool_to_inP (core_clockedQStarPred Q)
  have hspec := hP.choose_spec.choose_spec.choose_spec
    (pairProof (pairWord [true] (pairWord xF xRef)) pf)
  rw [hspec] at hacc
  injection hacc with ht
  dsimp only [clockedQStarPred] at ht
  rw [unpackPairProof_pairProof] at ht
  dsimp only at ht
  rw [pairWord_eq_pairProof, unpackPairProof_pairProof] at ht
  dsimp only at ht
  cases pf with
  | nil => cases ht
  | cons b rest =>
      dsimp only at ht
      simp only [beq_iff_eq, List.cons.injEq, Bool.true_eq_false, and_true, ↓reduceIte,
        pairWord_eq_pairProof, unpackPairProof_pairProof] at ht
      rcases hur : unpackPairProof rest with _ | ⟨p1, p2⟩
      · rw [hur] at ht; cases ht
      · rw [hur] at ht
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at ht
          exact ⟨false, rest, rfl, (Q.sound_unsat ht.1).symm⟩
        · simp only [↓reduceIte, Bool.and_eq_true] at ht
          exact ⟨true, rest, rfl, (satWitnessVerifier.accepts_sound ht.1).symm⟩

/-- The bare 1-state `0`-step `BinaryMachine` program `[[(0,0),(0,0),(0,0)]]` reading bit `0` of
any non-empty word in `0` transitions. -/
def zeroStepHeadProg : BinaryMachine.Program :=
  [[(0, 0), (0, 0), (0, 0)]]

/-- On every non-empty word `b :: rest`, `zeroStepHeadProg` halts in `0` transitions returning
`some b`. -/
theorem evaluate_zeroStepHeadProg (b : Bool) (rest : BWord) (fuel : Nat) :
    BinaryMachine.evaluate zeroStepHeadProg (b :: rest) fuel = some b := by
  have hhalt : BinaryMachine.haltOutput zeroStepHeadProg (BinaryMachine.initial (b :: rest)) = some b := by
    cases b <;> rfl
  have hstep : BinaryMachine.step zeroStepHeadProg (BinaryMachine.initial (b :: rest)) = none :=
    BinaryMachine.haltOutput_halts zeroStepHeadProg _ hhalt
  have hrun : ∀ n : Nat, BinaryMachine.boundedRun zeroStepHeadProg n (BinaryMachine.initial (b :: rest)) =
      (BinaryMachine.initial (b :: rest), 0) := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
        change BinaryMachine.tick zeroStepHeadProg
          (BinaryMachine.boundedRun zeroStepHeadProg k (BinaryMachine.initial (b :: rest))) = _
        rw [ih]
        simp [BinaryMachine.tick, hstep]
  dsimp only [BinaryMachine.evaluate]
  rw [hrun fuel]
  exact hhalt

/-- Total 2-state `O(1)`-time (`k = 0`) `BinaryMachine` program for `clockedQStarCRSystem`:
takes `0` steps on every non-empty word `b :: rest` and `1` step on `[]` (returning `some false`). -/
def qStarProg : BinaryMachine.Program :=
  [[(1, 4), (0, 0), (0, 0)], [(1, 0), (1, 0), (1, 0)]]

/-- Exact evaluation of `qStarProg`: returns `some b` in `0` steps on `b :: rest`, and `some false`
in `1` step on `[]`. -/
theorem evaluate_qStarProg_cons (b : Bool) (rest : BWord) (fuel : Nat) :
    BinaryMachine.evaluate qStarProg (b :: rest) fuel = some b := by
  have hhalt : BinaryMachine.haltOutput qStarProg (BinaryMachine.initial (b :: rest)) = some b := by
    cases b <;> rfl
  have hstep : BinaryMachine.step qStarProg (BinaryMachine.initial (b :: rest)) = none :=
    BinaryMachine.haltOutput_halts qStarProg _ hhalt
  have hrun : ∀ n : Nat, BinaryMachine.boundedRun qStarProg n (BinaryMachine.initial (b :: rest)) =
      (BinaryMachine.initial (b :: rest), 0) := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
        change BinaryMachine.tick qStarProg
          (BinaryMachine.boundedRun qStarProg k (BinaryMachine.initial (b :: rest))) = _
        rw [ih]
        simp [BinaryMachine.tick, hstep]
  dsimp only [BinaryMachine.evaluate]
  rw [hrun fuel]
  exact hhalt

/-- Exact totality of `qStarProg` on ALL binary words within `1 = 1 * (|z| + 1) ^ 0` step. -/
theorem evaluate_qStarProg_total (z : BWord) :
    BinaryMachine.evaluate qStarProg z (1 * (z.length + 1) ^ 0) = some (z.headD false) := by
  simp only [Nat.pow_zero, Nat.mul_one]
  cases z with
  | nil => rfl
  | cons b rest => exact evaluate_qStarProg_cons b rest 1

/-- **Constructive `O(1)` (`k = 0`) `ClockedPAPDecider` for `clockedQStarCRSystem Q`:**
Works unconditionally for EVERY `CookReckhowVerifier Q` and EVERY `sFn`, executing in `0` steps on
every valid proof-first packet `papPacket F pf` (`c = 1, k = 0` for totality on `[]`). -/
noncomputable def clockedQStarPAPDecider (Q : CookReckhowVerifier) (sFn : Nat → Nat) :
    ClockedPAPDecider (clockedQStarCRSystem Q) sFn where
  prog := qStarProg
  c := 1
  k := 0
  total := fun z => ⟨z.headD false, evaluate_qStarProg_total z⟩
  spec := fun F pf s _ hacc => by
    obtain ⟨b, rest, rfl, hb⟩ :=
      clockedQStarCRSystem_ref_head_eq_satWord Q (encodeFormula F.toFormula)
        (encodeFormula (aadkRefCNF F s).toFormula) pf hacc
    rw [SATCertificate.satWord_encodeFormula] at hb
    dsimp only [papPacket, papPacketWord]
    rw [List.cons_append, evaluate_qStarProg_cons, hb]

/-- Dedicated `0`-step receipt: `zeroStepHeadProg` decides `PAP` on `clockedQStarCRSystem Q` in
literally `0` transitions on every valid proof-first packet `papPacket F pf`. -/
theorem clockedQStar_zero_step_pap (Q : CookReckhowVerifier) {n : Nat} (F : CNF n)
    (pf : BWord) (s : Nat) (hacc : (clockedQStarCRSystem Q).provesUnsat (.ref F s) pf) :
    BinaryMachine.evaluate zeroStepHeadProg (papPacket F pf) 0 =
      some (FiniteSearch.sat F.toFormula) := by
  obtain ⟨b, rest, rfl, hb⟩ :=
    clockedQStarCRSystem_ref_head_eq_satWord Q (encodeFormula F.toFormula)
      (encodeFormula (aadkRefCNF F s).toFormula) pf hacc
  rw [SATCertificate.satWord_encodeFormula] at hb
  dsimp only [papPacket, papPacketWord]
  rw [List.cons_append, evaluate_zeroStepHeadProg, hb]

/-- **Clocked Proposition 5.10 Part 2 (`PolyBounded` Preservation for `clockedQStarCRSystem`):**
Whenever `Q : CookReckhowVerifier` is polynomially bounded (`NP = coNP`), `clockedQStarCRSystem Q`
is simultaneously `0`-step analyzable (`clockedQStarPAPDecider`) AND `PolyBounded`! -/
theorem clockedQStarCRSystem_polyBounded_of_polyBounded {Q : CookReckhowVerifier}
    (hQ : PolyBoundedProofs Q) : (clockedQStarCRSystem Q).PolyBounded := by
  obtain ⟨cQ, kQ, hQbd⟩ := hQ
  obtain ⟨cS, kS, hSbd⟩ := satWitnessVerifier_polyBounded
  let C := 3 * (cQ + cS + 1) + 4
  let K := max kQ kS
  refine ⟨C, K, fun z hz => ?_⟩
  dsimp only [taggedUnsatWord] at hz
  rcases huz : unpackPairProof z with _ | ⟨tag, body⟩
  · rw [huz] at hz; cases hz
  · rw [huz] at hz
    dsimp only at hz
    have hbody_le : body.length ≤ z.length := by
      have h := sndWord_length_le z
      rw [sndWord, unpairWord_eq_unpackPairProof, huz] at h
      exact h
    have hz1 : 1 ≤ z.length + 1 := Nat.succ_pos _
    have hpow1 : 1 ≤ (z.length + 1) ^ K := Nat.one_le_pow K _ hz1
    by_cases h0 : (tag == [false]) = true
    · simp only [h0, ↓reduceIte] at hz
      obtain ⟨pfF, hpfF_len, hpfF_acc⟩ := hQbd body hz
      refine ⟨false :: pfF, ?_, ?_⟩
      · have h1 : pfF.length ≤ cQ * (z.length + 1) ^ K := by
          calc pfF.length ≤ cQ * (body.length + 1) ^ kQ := hpfF_len
            _ ≤ cQ * (z.length + 1) ^ kQ :=
                Nat.mul_le_mul_left cQ (Nat.pow_le_pow_left (by omega) kQ)
            _ ≤ cQ * (z.length + 1) ^ K :=
                Nat.mul_le_mul_left cQ (Nat.pow_le_pow_right hz1 (le_max_left kQ kS))
        have hC : cQ + 1 ≤ C := by dsimp only [C]; omega
        calc (false :: pfF).length = pfF.length + 1 := rfl
          _ ≤ cQ * (z.length + 1) ^ K + (z.length + 1) ^ K := Nat.add_le_add h1 hpow1
          _ = (cQ + 1) * (z.length + 1) ^ K := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ C * (z.length + 1) ^ K := Nat.mul_le_mul_right _ hC
      · rw [ClockedVerifierFor.accepts_eq_true_iff]
        dsimp only [clockedQStarCRSystem, clockedQStarVerifier]
        set hP := corePolyTimeFn_bool_to_inP (core_clockedQStarPred Q)
        rw [hP.choose_spec.choose_spec.choose_spec (pairProof z (false :: pfF))]
        dsimp only [clockedQStarPred]
        rw [unpackPairProof_pairProof]
        dsimp only
        rw [huz]
        simp [h0, hpfF_acc]
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hz
      by_cases h1 : (tag == [true]) = true
      · simp only [h1, ↓reduceIte] at hz
        rcases hub : unpackPairProof body with _ | ⟨xF, xRef⟩
        · rw [hub] at hz; cases hz
        · rw [hub] at hz
          have hxF_le : xF.length ≤ z.length := by
            have h := fstWord_length_le body
            rw [fstWord, unpairWord_eq_unpackPairProof, hub] at h
            dsimp only [Option.getD_some] at h
            omega
          have hxRef_le : xRef.length ≤ z.length := by
            have h := sndWord_length_le body
            rw [sndWord, unpairWord_eq_unpackPairProof, hub] at h
            dsimp only [Option.getD_some] at h
            omega
          obtain ⟨pfRef, hpfRef_len, hpfRef_acc⟩ := hQbd xRef hz
          have hpfRef_K : pfRef.length ≤ cQ * (z.length + 1) ^ K := by
            calc pfRef.length ≤ cQ * (xRef.length + 1) ^ kQ := hpfRef_len
              _ ≤ cQ * (z.length + 1) ^ kQ :=
                  Nat.mul_le_mul_left cQ (Nat.pow_le_pow_left (by omega) kQ)
              _ ≤ cQ * (z.length + 1) ^ K :=
                  Nat.mul_le_mul_left cQ (Nat.pow_le_pow_right hz1 (le_max_left kQ kS))
          cases hsat : satWord xF with
          | true =>
              obtain ⟨w, hw_len, hw_acc⟩ := hSbd xF hsat
              have hw_K : w.length ≤ cS * (z.length + 1) ^ K := by
                calc w.length ≤ cS * (xF.length + 1) ^ kS := hw_len
                  _ ≤ cS * (z.length + 1) ^ kS :=
                      Nat.mul_le_mul_left cS (Nat.pow_le_pow_left (by omega) kS)
                  _ ≤ cS * (z.length + 1) ^ K :=
                      Nat.mul_le_mul_left cS (Nat.pow_le_pow_right hz1 (le_max_right kQ kS))
              refine ⟨true :: pairProof w pfRef, ?_, ?_⟩
              · have hsum : (true :: pairProof w pfRef).length = 2 * w.length + pfRef.length + 2 := by
                  simp [pairProof_length]
                rw [hsum]
                have h2w : 2 * w.length ≤ (2 * cS) * (z.length + 1) ^ K := by
                  rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 hw_K
                have h2 : 2 ≤ 2 * (z.length + 1) ^ K := Nat.le_mul_of_pos_right 2 hpow1
                have hC : 2 * cS + cQ + 2 ≤ C := by dsimp only [C]; omega
                calc 2 * w.length + pfRef.length + 2
                    ≤ (2 * cS) * (z.length + 1) ^ K + cQ * (z.length + 1) ^ K +
                        2 * (z.length + 1) ^ K := by omega
                  _ = (2 * cS + cQ + 2) * (z.length + 1) ^ K := by ring
                  _ ≤ C * (z.length + 1) ^ K := Nat.mul_le_mul_right _ hC
              · rw [ClockedVerifierFor.accepts_eq_true_iff]
                dsimp only [clockedQStarCRSystem, clockedQStarVerifier]
                set hP := corePolyTimeFn_bool_to_inP (core_clockedQStarPred Q)
                rw [hP.choose_spec.choose_spec.choose_spec (pairProof z (true :: pairProof w pfRef))]
                dsimp only [clockedQStarPred]
                rw [unpackPairProof_pairProof]
                dsimp only
                rw [huz]
                simp [h0, h1, hub, hw_acc, hpfRef_acc]
          | false =>
              have hcoF : coSatWord xF = true := (coSatWord_eq_true_iff xF).mpr hsat
              obtain ⟨pfF, hpfF_len, hpfF_acc⟩ := hQbd xF hcoF
              have hpfF_K : pfF.length ≤ cQ * (z.length + 1) ^ K := by
                calc pfF.length ≤ cQ * (xF.length + 1) ^ kQ := hpfF_len
                  _ ≤ cQ * (z.length + 1) ^ kQ :=
                      Nat.mul_le_mul_left cQ (Nat.pow_le_pow_left (by omega) kQ)
                  _ ≤ cQ * (z.length + 1) ^ K :=
                      Nat.mul_le_mul_left cQ (Nat.pow_le_pow_right hz1 (le_max_left kQ kS))
              refine ⟨false :: pairProof pfF pfRef, ?_, ?_⟩
              · have hsum : (false :: pairProof pfF pfRef).length =
                    2 * pfF.length + pfRef.length + 2 := by
                  simp [pairProof_length]
                rw [hsum]
                have h2f : 2 * pfF.length ≤ (2 * cQ) * (z.length + 1) ^ K := by
                  rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 hpfF_K
                have h2 : 2 ≤ 2 * (z.length + 1) ^ K := Nat.le_mul_of_pos_right 2 hpow1
                have hC : 2 * cQ + cQ + 2 ≤ C := by dsimp only [C]; omega
                calc 2 * pfF.length + pfRef.length + 2
                    ≤ (2 * cQ) * (z.length + 1) ^ K + cQ * (z.length + 1) ^ K +
                        2 * (z.length + 1) ^ K := by omega
                  _ = (2 * cQ + cQ + 2) * (z.length + 1) ^ K := by ring
                  _ ≤ C * (z.length + 1) ^ K := Nat.mul_le_mul_right _ hC
              · rw [ClockedVerifierFor.accepts_eq_true_iff]
                dsimp only [clockedQStarCRSystem, clockedQStarVerifier]
                set hP := corePolyTimeFn_bool_to_inP (core_clockedQStarPred Q)
                rw [hP.choose_spec.choose_spec.choose_spec (pairProof z (false :: pairProof pfF pfRef))]
                dsimp only [clockedQStarPred]
                rw [unpackPairProof_pairProof]
                dsimp only
                rw [huz]
                simp [h0, h1, hub, hpfF_acc, hpfRef_acc]
      · simp [h1] at hz

end ClockedProofAnalysisKernel

/-! ## Section 3: Three-Layer Unconditional Anti-Collapse -/

section ThreeLayerAntiCollapse

/-! ### Layer 1: Unconditional `k = 0` (`O(1)`-Time) Prefix-Blindness Separation -/

/-- Tape agreement up to `r` cells strictly to the right of the head. -/
private def TapeAgreeAt (r : Nat) (t₁ t₂ : TapeData) : Prop :=
  t₁.1 = t₂.1 ∧ t₁.2.1 = t₂.2.1 ∧ t₁.2.2.take r = t₂.2.2.take r

private theorem tapeAgreeAt_mono {r₁ r₂ : Nat} {t₁ t₂ : TapeData}
    (hle : r₁ ≤ r₂) (h : TapeAgreeAt r₂ t₁ t₂) : TapeAgreeAt r₁ t₁ t₂ := by
  refine ⟨h.1, h.2.1, ?_⟩
  have := congrArg (List.take r₁) h.2.2
  simpa only [List.take_take, Nat.min_eq_left hle] using this

private theorem tapeAgreeAt_left {r : Nat} {t₁ t₂ : TapeData}
    (h : TapeAgreeAt r t₁ t₂) : TapeAgreeAt (r + 1) (BinaryMachine.left t₁) (BinaryMachine.left t₂) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simp [BinaryMachine.left, h1], by simp [BinaryMachine.left, h1], ?_⟩
  simp [BinaryMachine.left, h2, h3]

private theorem tapeAgreeAt_right {r : Nat} {t₁ t₂ : TapeData}
    (h : TapeAgreeAt (r + 1) t₁ t₂) :
    TapeAgreeAt r (BinaryMachine.right t₁) (BinaryMachine.right t₂) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simp [BinaryMachine.right, h1, h2], ?_, ?_⟩
  · cases hr1 : t₁.2.2 <;> cases hr2 : t₂.2.2 <;> simp [hr1, hr2] at h3
    · simp [BinaryMachine.right, hr1, hr2]
    · simp [BinaryMachine.right, hr1, hr2, h3.1]
  · cases hr1 : t₁.2.2 <;> cases hr2 : t₂.2.2 <;> simp [hr1, hr2] at h3
    · simp [BinaryMachine.right, hr1, hr2]
    · simp [BinaryMachine.right, hr1, hr2, h3.2]

private theorem tapeAgreeAt_write {r : Nat} {t₁ t₂ : TapeData} (s : Symbol)
    (h : TapeAgreeAt r t₁ t₂) :
    TapeAgreeAt r (BinaryMachine.write s t₁) (BinaryMachine.write s t₂) :=
  ⟨h.1, rfl, h.2.2⟩

private theorem tick_tapeAgreeAt (p : BinaryMachine.Program) {r : Nat}
    {s₁ s₂ : BinaryMachine.Config × Nat}
    (hq : s₁.1.1 = s₂.1.1) (ht : TapeAgreeAt (r + 1) s₁.1.2 s₂.1.2) :
    (BinaryMachine.tick p s₁).1.1 = (BinaryMachine.tick p s₂).1.1 ∧
    TapeAgreeAt r (BinaryMachine.tick p s₁).1.2 (BinaryMachine.tick p s₂).1.2 := by
  have hlook : BinaryMachine.lookup p s₁.1.1 s₁.1.2.2.1 =
      BinaryMachine.lookup p s₂.1.1 s₂.1.2.2.1 := by
    rw [hq, ht.2.1]
  dsimp only [BinaryMachine.tick]
  unfold BinaryMachine.step
  rw [hlook]
  cases hl : BinaryMachine.lookup p s₂.1.1 s₂.1.2.2.1 with
  | none => exact ⟨hq, tapeAgreeAt_mono (Nat.le_succ r) ht⟩
  | some ins =>
      dsimp only [Option.bind]
      by_cases hlt : ins.1 < p.length
      · simp only [hlt, ↓reduceIte]
        dsimp only [BinaryMachine.action]
        split_ifs with h1 h2 h3 h4 h5
        · exact ⟨rfl, tapeAgreeAt_mono (by omega) (tapeAgreeAt_left ht)⟩
        · exact ⟨rfl, tapeAgreeAt_right ht⟩
        · exact ⟨rfl, tapeAgreeAt_mono (Nat.le_succ r) (tapeAgreeAt_write none ht)⟩
        · exact ⟨rfl, tapeAgreeAt_mono (Nat.le_succ r) (tapeAgreeAt_write (some false) ht)⟩
        · exact ⟨rfl, tapeAgreeAt_mono (Nat.le_succ r) (tapeAgreeAt_write (some true) ht)⟩
        · exact ⟨hq, tapeAgreeAt_mono (Nat.le_succ r) ht⟩
      · simp only [hlt, ↓reduceIte]
        exact ⟨hq, tapeAgreeAt_mono (Nat.le_succ r) ht⟩

private theorem boundedRun_tapeAgreeAt (p : BinaryMachine.Program) :
    ∀ (fuel r : Nat) {c₁ c₂ : BinaryMachine.Config},
      c₁.1 = c₂.1 → TapeAgreeAt (fuel + r) c₁.2 c₂.2 →
      (BinaryMachine.boundedRun p fuel c₁).1.1 = (BinaryMachine.boundedRun p fuel c₂).1.1 ∧
      TapeAgreeAt r (BinaryMachine.boundedRun p fuel c₁).1.2
        (BinaryMachine.boundedRun p fuel c₂).1.2
  | 0, r, c₁, c₂, hq, ht => by
      change c₁.1 = c₂.1 ∧ TapeAgreeAt r c₁.2 c₂.2
      exact ⟨hq, by simpa only [Nat.zero_add] using ht⟩
  | fuel + 1, r, c₁, c₂, hq, ht => by
      have ht' : TapeAgreeAt (fuel + (r + 1)) c₁.2 c₂.2 := by
        rwa [show fuel + (r + 1) = fuel + 1 + r by omega]
      obtain ⟨hq1, ht1⟩ := boundedRun_tapeAgreeAt p fuel (r + 1) hq ht'
      exact tick_tapeAgreeAt p hq1 ht1

private theorem initial_tapeAgreeAt {fuel : Nat} {x y : BWord}
    (h : x.take (fuel + 1) = y.take (fuel + 1)) :
    TapeAgreeAt fuel (BinaryMachine.initial x).2 (BinaryMachine.initial y).2 := by
  cases x with
  | nil =>
      cases y with
      | nil => exact ⟨rfl, rfl, rfl⟩
      | cons _ _ => simp at h
  | cons a xs =>
      cases y with
      | nil => simp at h
      | cons b ys =>
          simp only [List.take_succ_cons, List.cons.injEq] at h
          refine ⟨rfl, by simp [BinaryMachine.initial, h.1], ?_⟩
          simp only [BinaryMachine.initial, List.map_cons, List.tail_cons, ← List.map_take, h.2]

/-- **Physical `BinaryMachine` Prefix-Locality for `evaluate`:**
In `fuel` transitions a `BinaryMachine` can inspect at most the first `fuel + 1` input bits; any
two inputs agreeing on `.take (fuel + 1)` produce identical `BinaryMachine.evaluate` results. -/
theorem evaluate_eq_of_take_eq (p : BinaryMachine.Program) {fuel : Nat} {x y : BWord}
    (h : x.take (fuel + 1) = y.take (fuel + 1)) :
    BinaryMachine.evaluate p x fuel = BinaryMachine.evaluate p y fuel := by
  obtain ⟨hq, ht⟩ := boundedRun_tapeAgreeAt p fuel 0
    (c₁ := BinaryMachine.initial x) (c₂ := BinaryMachine.initial y) rfl
    (by simpa only [Nat.add_zero] using initial_tapeAgreeAt h)
  dsimp only [BinaryMachine.evaluate, BinaryMachine.haltOutput]
  rw [hq, ht.2.1]

/-- **Physical `BinaryMachine` Prefix-Locality for `evalTransducer` Head Bit:**
If two inputs agree on `.take (fuel + 1)`, then the head bits (`Option.map List.head?`) of
`evalTransducer p x fuel` and `evalTransducer p y fuel` are identical. -/
theorem evalTransducer_head?_eq_of_take_eq (p : BinaryMachine.Program) {fuel : Nat} {x y : BWord}
    (h : x.take (fuel + 1) = y.take (fuel + 1)) :
    (evalTransducer p x fuel).map List.head? = (evalTransducer p y fuel).map List.head? := by
  obtain ⟨hq, ht⟩ := boundedRun_tapeAgreeAt p fuel 0
    (c₁ := BinaryMachine.initial x) (c₂ := BinaryMachine.initial y) rfl
    (by simpa only [Nat.add_zero] using initial_tapeAgreeAt h)
  have hHalt : isHaltConfig p (BinaryMachine.boundedRun p fuel (BinaryMachine.initial x)).1 =
      isHaltConfig p (BinaryMachine.boundedRun p fuel (BinaryMachine.initial y)).1 := by
    dsimp only [isHaltConfig]; rw [hq, ht.2.1]
  dsimp only [evalTransducer, haltWordOutput]
  rw [hHalt]
  cases isHaltConfig p (BinaryMachine.boundedRun p fuel (BinaryMachine.initial y)).1 with
  | false => rfl
  | true =>
      dsimp only [Option.map_some, tapeWord]
      rw [ht.2.1]
      cases (BinaryMachine.boundedRun p fuel (BinaryMachine.initial y)).1.2.2.1 with
      | none => rfl
      | some b => rfl

/-- Canonical `dagResVerifier` proof prefix lemma: every proof `pf` accepted by `dagResVerifier`
on `encodeFormula cnf.toFormula` begins with `[true, false, false] ++ List.replicate (n + 1) true`. -/
theorem dagResVerifier_accepts_cnf_prefix {n : Nat} {cnf : CNF n} {pf : BWord}
    (h : dagResVerifier.accepts (encodeFormula cnf.toFormula) pf = true) :
    ∃ tail : BWord, pf = [true, false, false] ++ List.replicate (n + 1) true ++ tail := by
  rw [dagResVerifier_accepts_formula_iff] at h
  dsimp only [checkDAGProofWord] at h
  simp only [isCanonicalCNFWord_encodeCanonical, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨htag, hraw⟩, hx⟩, _⟩
  obtain ⟨n', cnf', hnW, hcnfW⟩ := checkRawCNFW_iff.mp hraw
  rw [hnW, hcnfW, encodeCanonicalFormulaW_eq] at hx
  have hinj := SATCertificate.encodeFormula_injective hx
  injection hinj with hn_eq _
  subst hn_eq
  -- Unpack `pf = pairWord [false] rest` from `fstWord pf = [false]`.
  have hpf_eq : pf = pairWord [false] (sndWord pf) := by
    dsimp only [fstWord, sndWord] at htag ⊢
    rcases hu : unpairWord pf with _ | ⟨a, rest⟩
    · rw [hu] at htag; cases htag
    · rw [hu] at htag
      dsimp only [Option.getD_some] at htag ⊢
      subst htag
      dsimp only [unpairWord] at hu
      rcases hp : parseUnary pf with _ | ⟨m, q⟩
      · rw [hp] at hu; cases hu
      · rw [hp] at hu
        dsimp only at hu
        split_ifs at hu with hle
        injection hu with hpair
        have hm : q.take m = [false] := congrArg Prod.fst hpair
        have hr : q.drop m = rest := congrArg Prod.snd hpair
        have hmlen : m = 1 := by
          have := congrArg List.length hm
          rw [List.length_take, Nat.min_eq_left hle] at this
          exact this
        subst hmlen
        have hpf_u := parseUnary_sound hp
        rw [hpf_u, ← List.take_append_drop 1 q, hm, hr]
        rfl
  -- Unpack `sndWord pf = pairWord (unary n) r1` from `fstWord (sndWord pf) = unary n`.
  set rest := sndWord pf
  have hrest_eq : rest = pairWord (unary n) (sndWord rest) := by
    dsimp only [fstWord, sndWord] at hnW ⊢
    rcases hu : unpairWord rest with _ | ⟨a, r1⟩
    · rw [hu] at hnW
      have := congrArg List.length hnW
      simp [unary_length] at this
    · rw [hu] at hnW
      dsimp only [Option.getD_some] at hnW ⊢
      rw [hnW] at hu
      dsimp only [unpairWord] at hu
      rcases hp : parseUnary rest with _ | ⟨m, q⟩
      · rw [hp] at hu; cases hu
      · rw [hp] at hu
        dsimp only at hu
        split_ifs at hu with hle
        injection hu with hpair
        have hm : q.take m = unary n := congrArg Prod.fst hpair
        have hr : q.drop m = r1 := congrArg Prod.snd hpair
        have hmlen : m = (unary n).length := by
          have := congrArg List.length hm
          rw [List.length_take, Nat.min_eq_left hle] at this
          exact this
        subst hmlen
        rw [parseUnary_sound hp, ← List.take_append_drop (unary n).length q, hm, hr]
        simp only [pairWord, List.append_assoc]
  generalize sndWord rest = sRest at hrest_eq
  refine ⟨[false] ++ unary n ++ sRest, ?_⟩
  rw [hpf_eq, hrest_eq]
  have hu1 : unary 1 = [true, false] := rfl
  have huN : unary (unary n).length = List.replicate (n + 1) true ++ [false] := by
    rw [unary_length]; rfl
  simp only [pairWord, List.length_singleton, hu1, huN, List.append_assoc, List.cons_append,
    List.nil_append]

/-- Helper: whenever `a` has length `≥ r`, `(a ++ b).take r = a.take r`. -/
private theorem take_append_of_le {α : Type} {a b : List α} {r : Nat} (h : r ≤ a.length) :
    (a ++ b).take r = a.take r := by
  rw [List.take_append_of_le_length h]

/-- **Layer 1 Anti-Collapse Theorem A (No `k = 0` `ClockedPAPDecider` for `clockedDagResCRSystem`):**
For EVERY threshold `sFn` beaten at arbitrarily large 4D grid sizes (in particular, EVERY polynomial
`sFn`, including `sFn n := 500 * n ^ 3`), NO `k = 0` (`O(1)`-time) `ClockedPAPDecider` exists for
`clockedDagResCRSystem`. -/
theorem no_const_time_clockedPAPDecider_dagRes (sFn : Nat → Nat)
    (hsub : ∀ mMin : Nat, ∃ m : Nat, 2 ≤ m ∧
      mMin ≤ m ∧ 2 * max (sFn (grid4NumE m)) 1 + 1 < 2 ^ (m ^ 2 / 4096)) :
    ∀ D : ClockedPAPDecider clockedDagResCRSystem sFn, D.k ≠ 0 := by
  intro D hk0
  let c := D.c
  -- Satisfiable instance: empty CNF on `c + 1` variables at `s₁ := max (sFn (c + 1)) 1`.
  let Fsat : CNF (c + 1) := []
  let s₁ := max (sFn (c + 1)) 1
  have hsat_unsat : CNF.Unsatisfiable (aadkRefCNF Fsat s₁) :=
    aadkRefCNF_unsat_of_sat Fsat s₁ (fun _ => false) rfl
  obtain ⟨pfSat, hpfSat⟩ := clockedDagResCRSystem.complete (T := .ref Fsat s₁) hsat_unsat
  -- Unsatisfiable instance: large 4D grid Tseitin CNF with `grid4NumE m ≥ c + 1`.
  obtain ⟨m, hm, hm_ge, hgap⟩ := hsub (c + 2)
  let Funsat : CNF (grid4NumE m) := gridTseitinCNF m hm
  let s₂ := max (sFn (grid4NumE m)) 1
  have hunsat_ref : CNF.Unsatisfiable (aadkRefCNF Funsat s₂) :=
    aadkRefCNF_gridTseitin_unsat hm hgap
  obtain ⟨pfUnsat, hpfUnsat⟩ := clockedDagResCRSystem.complete (T := .ref Funsat s₂) hunsat_ref
  -- Extract canonical `dagResVerifier` prefixes of length `≥ c + 4` on both proofs!
  have haccSat : dagResVerifier.accepts (encodeFormula (aadkRefCNF Fsat s₁).toFormula) pfSat = true :=
    (ofCookReckhowVerifier_provesUnsat_ref dagResVerifier Fsat s₁ pfSat).mp hpfSat
  have haccUnsat : dagResVerifier.accepts (encodeFormula (aadkRefCNF Funsat s₂).toFormula) pfUnsat = true :=
    (ofCookReckhowVerifier_provesUnsat_ref dagResVerifier Funsat s₂ pfUnsat).mp hpfUnsat
  obtain ⟨t₁, ht₁⟩ := dagResVerifier_accepts_cnf_prefix haccSat
  obtain ⟨t₂, ht₂⟩ := dagResVerifier_accepts_cnf_prefix haccUnsat
  have hN1 : c + 1 ≤ aadkRefVarCount (c + 1) Fsat.length s₁ := by
    have hs1 : 1 ≤ s₁ := le_max_right _ _
    have hst : c + 1 ≤ aadkBlockStride (c + 1) Fsat.length s₁ := by
      dsimp only [aadkBlockStride]; omega
    calc c + 1 ≤ 1 * aadkBlockStride (c + 1) Fsat.length s₁ := by omega
      _ ≤ s₁ * aadkBlockStride (c + 1) Fsat.length s₁ := Nat.mul_le_mul_right _ hs1
  have hN2 : c + 1 ≤ aadkRefVarCount (grid4NumE m) Funsat.length s₂ := by
    have hs2 : 1 ≤ s₂ := le_max_right _ _
    have hg : c + 1 ≤ grid4NumE m := by
      dsimp only [grid4NumE]
      have hm1 : 1 ≤ m - 1 := by omega
      have hprod : 1 ≤ m * (m * (m - 1)) :=
        Nat.mul_pos (by omega) (Nat.mul_pos (by omega) hm1)
      have hle : m ≤ m * (m * (m * (m - 1))) := Nat.le_mul_of_pos_right m hprod
      omega
    have hst : c + 1 ≤ aadkBlockStride (grid4NumE m) Funsat.length s₂ := by
      dsimp only [aadkBlockStride]; omega
    calc c + 1 ≤ 1 * aadkBlockStride (grid4NumE m) Funsat.length s₂ := by omega
      _ ≤ s₂ * aadkBlockStride (grid4NumE m) Funsat.length s₂ := Nat.mul_le_mul_right _ hs2
  -- Both proof-first packets agree on their first `c + 1` bits!
  have htake : (papPacket Fsat pfSat).take (c + 1) = (papPacket Funsat pfUnsat).take (c + 1) := by
    dsimp only [papPacket, papPacketWord]
    rw [ht₁, ht₂]
    have hpre : ∀ (N : Nat) (rest : BWord), c + 1 ≤ N →
        ([true, false, false] ++ (List.replicate (N + 1) true ++ rest)).take (c + 1) =
        ([true, false, false] ++ List.replicate (c + 1) true).take (c + 1) := by
      intro N rest hN
      have hrep : List.replicate (N + 1) true =
          List.replicate (c + 1) true ++ List.replicate (N - c) true := by
        rw [← List.replicate_add]
        congr 1; omega
      rw [hrep]
      simp only [List.append_assoc]
      have hlen : c + 1 ≤ ([true, false, false] ++ List.replicate (c + 1) true).length := by simp
      rw [← List.append_assoc [true, false, false] (List.replicate (c + 1) true),
        take_append_of_le hlen]
    rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc,
      hpre _ (t₁ ++ encodeFormula Fsat.toFormula) hN1,
      hpre _ (t₂ ++ encodeFormula Funsat.toFormula) hN2]
  have hevEq := evaluate_eq_of_take_eq D.prog htake
  have hspSat := D.spec Fsat pfSat s₁ (le_max_left _ _) hpfSat
  have hspUnsat := D.spec Funsat pfUnsat s₂ (le_max_left _ _) hpfUnsat
  rw [hk0, Nat.pow_zero, Nat.mul_one] at hspSat hspUnsat
  have hsatT : FiniteSearch.sat Fsat.toFormula = true :=
    (FiniteSearch.sat_iff_satisfiable Fsat.toFormula).mpr
      ⟨fun _ => false, (CNF.eval_toFormula Fsat _).trans rfl⟩
  have hsatF : FiniteSearch.sat Funsat.toFormula = false := by
    have hco := (coSatWord_encodeFormula_cnf_iff Funsat).mpr (gridTseitin_unsat m hm).1
    rw [coSatWord_eq_true_iff, SATCertificate.satWord_encodeFormula] at hco
    exact hco
  rw [hsatT] at hspSat
  rw [hsatF] at hspUnsat
  rw [hspSat, hspUnsat] at hevEq
  cases hevEq

/-- Corollary: NO `k = 0` `ClockedPAPDecider` exists for `clockedDagResCRSystem` at the canonical
cubic threshold `sFn n := 500 * n ^ 3` (contrasting with `clockedQStarPAPDecider`, which has
`k = 0`!). -/
theorem no_const_time_clockedPAPDecider_dagRes_cubic :
    ∀ D : ClockedPAPDecider clockedDagResCRSystem (fun n => 500 * n ^ 3), D.k ≠ 0 := by
  refine no_const_time_clockedPAPDecider_dagRes (fun n => 500 * n ^ 3) fun mMin => ?_
  obtain ⟨m, hm, hge, hlt⟩ := exists_grid_beats_poly 500 3 mMin
  refine ⟨m, hm, hge, ?_⟩
  have h1 : 500 * (grid4NumE m) ^ 3 ≤ 500 * (grid4NumE m + 1) ^ 3 :=
    Nat.mul_le_mul_left 500 (Nat.pow_le_pow_left (Nat.le_succ _) 3)
  have hmax : max (500 * (grid4NumE m) ^ 3) 1 ≤ 500 * (grid4NumE m + 1) ^ 3 + 1 := by omega
  omega

/-- **Layer 1 Anti-Collapse Theorem B (No `k = 0` `ClockedEFExtractionWitness` for
`clockedDagResCRSystem` at any sub-exponential `sFn`):**
Any `ClockedEFExtractionWitness clockedDagResCRSystem` with a polynomial threshold `sFn` MUST have
`W.k ≠ 0` (cannot extract in `O(1)` time). -/
theorem no_const_time_clockedEFExtraction_dagRes (W : ClockedEFExtractionWitness clockedDagResCRSystem)
    (hpoly : ∃ C d : Nat, ∀ N : Nat, W.sFn N ≤ C * (N + 1) ^ d) :
    W.k ≠ 0 := by
  intro hk0
  obtain ⟨C, d, hbd⟩ := hpoly
  let c := W.c
  let Fsat : CNF (c + 1) := []
  have hs1_pos : 1 ≤ W.sFn (c + 1) := by
    have := W.sFn_ge (c + 1)
    have hpow : 1 ≤ (c + 1) ^ 3 := Nat.one_le_pow 3 (c + 1) (Nat.succ_pos c)
    omega
  obtain ⟨pfSat, hpfSat⟩ := clockedDagResCRSystem.complete (T := .ref Fsat (W.sFn (c + 1)))
    (aadkRefCNF_unsat_of_sat Fsat (W.sFn (c + 1)) (fun _ => false) rfl)
  obtain ⟨m, hm, hm_ge, hlt⟩ := exists_grid_beats_poly C d (c + 2)
  let Funsat : CNF (grid4NumE m) := gridTseitinCNF m hm
  have hgap : 2 * W.sFn (grid4NumE m) + 1 < 2 ^ (m ^ 2 / 4096) := by
    have := hbd (grid4NumE m); omega
  obtain ⟨pfUnsat, hpfUnsat⟩ := clockedDagResCRSystem.complete
    (T := .ref Funsat (W.sFn (grid4NumE m))) (aadkRefCNF_gridTseitin_unsat hm hgap)
  have hs2_pos : 1 ≤ W.sFn (grid4NumE m) := by
    have hg : 1 ≤ grid4NumE m := by
      dsimp only [grid4NumE]
      have hm1 : 1 ≤ m - 1 := by omega
      have hprod : 1 ≤ m * (m * (m * (m - 1))) :=
        Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) hm1))
      omega
    have := W.sFn_ge (grid4NumE m)
    have hpow : 1 ≤ (grid4NumE m) ^ 3 := Nat.one_le_pow 3 _ hg
    omega
  have haccSat : dagResVerifier.accepts (encodeFormula (aadkRefCNF Fsat (W.sFn (c + 1))).toFormula) pfSat = true :=
    (ofCookReckhowVerifier_provesUnsat_ref dagResVerifier Fsat (W.sFn (c + 1)) pfSat).mp hpfSat
  have haccUnsat : dagResVerifier.accepts
      (encodeFormula (aadkRefCNF Funsat (W.sFn (grid4NumE m))).toFormula) pfUnsat = true :=
    (ofCookReckhowVerifier_provesUnsat_ref dagResVerifier Funsat (W.sFn (grid4NumE m)) pfUnsat).mp hpfUnsat
  obtain ⟨t₁, ht₁⟩ := dagResVerifier_accepts_cnf_prefix haccSat
  obtain ⟨t₂, ht₂⟩ := dagResVerifier_accepts_cnf_prefix haccUnsat
  have hN1 : c + 1 ≤ aadkRefVarCount (c + 1) Fsat.length (W.sFn (c + 1)) := by
    have hst : c + 1 ≤ aadkBlockStride (c + 1) Fsat.length (W.sFn (c + 1)) := by
      dsimp only [aadkBlockStride]; omega
    calc c + 1 ≤ 1 * aadkBlockStride (c + 1) Fsat.length (W.sFn (c + 1)) := by omega
      _ ≤ W.sFn (c + 1) * aadkBlockStride (c + 1) Fsat.length (W.sFn (c + 1)) :=
          Nat.mul_le_mul_right _ hs1_pos
  have hN2 : c + 1 ≤ aadkRefVarCount (grid4NumE m) Funsat.length (W.sFn (grid4NumE m)) := by
    have hg : c + 1 ≤ grid4NumE m := by
      dsimp only [grid4NumE]
      have hm1 : 1 ≤ m - 1 := by omega
      have hprod : 1 ≤ m * (m * (m - 1)) :=
        Nat.mul_pos (by omega) (Nat.mul_pos (by omega) hm1)
      have hle : m ≤ m * (m * (m * (m - 1))) := Nat.le_mul_of_pos_right m hprod
      omega
    have hst : c + 1 ≤ aadkBlockStride (grid4NumE m) Funsat.length (W.sFn (grid4NumE m)) := by
      dsimp only [aadkBlockStride]; omega
    calc c + 1 ≤ 1 * aadkBlockStride (grid4NumE m) Funsat.length (W.sFn (grid4NumE m)) := by omega
      _ ≤ W.sFn (grid4NumE m) * aadkBlockStride (grid4NumE m) Funsat.length (W.sFn (grid4NumE m)) :=
          Nat.mul_le_mul_right _ hs2_pos
  have htake : (papPacket Fsat pfSat).take (c + 1) = (papPacket Funsat pfUnsat).take (c + 1) := by
    dsimp only [papPacket, papPacketWord]
    rw [ht₁, ht₂]
    have hpre : ∀ (N : Nat) (rest : BWord), c + 1 ≤ N →
        ([true, false, false] ++ (List.replicate (N + 1) true ++ rest)).take (c + 1) =
        ([true, false, false] ++ List.replicate (c + 1) true).take (c + 1) := by
      intro N rest hN
      have hrep : List.replicate (N + 1) true =
          List.replicate (c + 1) true ++ List.replicate (N - c) true := by
        rw [← List.replicate_add]
        congr 1; omega
      rw [hrep]
      simp only [List.append_assoc]
      have hlen : c + 1 ≤ ([true, false, false] ++ List.replicate (c + 1) true).length := by simp
      rw [← List.append_assoc [true, false, false] (List.replicate (c + 1) true),
        take_append_of_le hlen]
    rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc,
      hpre _ (t₁ ++ encodeFormula Fsat.toFormula) hN1,
      hpre _ (t₂ ++ encodeFormula Funsat.toFormula) hN2]
  have hhdEq := evalTransducer_head?_eq_of_take_eq W.prog htake
  obtain ⟨outSat, hevSat, hSatSpec, _⟩ := W.extract_spec Fsat pfSat hpfSat
  obtain ⟨outUnsat, hevUnsat, _, hUnsatSpec⟩ := W.extract_spec Funsat pfUnsat hpfUnsat
  rw [hk0, Nat.pow_zero, Nat.mul_one] at hevSat hevUnsat
  obtain ⟨bits, houtSat, _, _⟩ := hSatSpec ⟨fun _ => false, rfl⟩
  have houtUnsat := hUnsatSpec (gridTseitin_unsat m hm).1
  rw [hevSat, hevUnsat, houtSat, houtUnsat] at hhdEq
  cases hhdEq

/-! ### Layer 2: Complexity-Theoretic Anti-Collapse (Exact `Automatable` / `WeaklyAutomatable` Bridges) -/

/-- Exact equivalence between `ClockedSystemAutomatableOn (ofCookReckhowVerifier V) AllFormulaWords`
and live `ProofAutomatabilityCore.Automatable V`. -/
theorem clockedAutomatable_ofCookReckhow_iff (V : CookReckhowVerifier) :
    ClockedSystemAutomatableOn (ofCookReckhowVerifier V) AllFormulaWords ↔
      Automatable V := by
  constructor
  · rintro ⟨prog, c, k, h⟩
    refine ⟨prog, c, k, fun x π hπ => ?_⟩
    obtain ⟨pf, hpf, hev⟩ :=
      h x π trivial ((ofCookReckhowVerifier_accepts_plainWord V x π).mpr hπ)
    exact ⟨pf, (ofCookReckhowVerifier_accepts_plainWord V x pf).mp hpf, hev⟩
  · rintro ⟨prog, c, k, h⟩
    refine ⟨prog, c, k, fun x pfOpt _ hpf => ?_⟩
    obtain ⟨pf, hpf', hev⟩ :=
      h x pfOpt ((ofCookReckhowVerifier_accepts_plainWord V x pfOpt).mp hpf)
    exact ⟨pf, (ofCookReckhowVerifier_accepts_plainWord V x pf).mpr hpf', hev⟩

/-- Exact equivalence between `ClockedSystemAutomatableOn S AllFormulaWords` and
`Automatable S.toCookReckhowVerifier` for ANY `ClockedEncodedCRSystem S`. -/
theorem clockedAutomatable_iff_toCookReckhow (S : ClockedEncodedCRSystem) :
    ClockedSystemAutomatableOn S AllFormulaWords ↔
      Automatable S.toCookReckhowVerifier := by
  constructor
  · rintro ⟨prog, c, k, h⟩
    refine ⟨prog, c, k, fun x π hπ => ?_⟩
    obtain ⟨pf, hpf, hev⟩ := h x π trivial ((S.toCookReckhowVerifier_accepts x π).mp hπ)
    exact ⟨pf, (S.toCookReckhowVerifier_accepts x pf).mpr hpf, hev⟩
  · rintro ⟨prog, c, k, h⟩
    refine ⟨prog, c, k, fun x pfOpt _ hpf => ?_⟩
    obtain ⟨pf, hpf', hev⟩ := h x pfOpt ((S.toCookReckhowVerifier_accepts x pfOpt).mpr hpf)
    exact ⟨pf, (S.toCookReckhowVerifier_accepts x pf).mp hpf', hev⟩

/-- Exact equivalence between `ClockedSystemWeaklyAutomatableOn S AllFormulaWords` and
`WeaklyAutomatable S.toCookReckhowVerifier` (proved via Pudlák's 2003 characterization
`weaklyAutomatable_iff_poly_distinguisher_sat_ref`). -/
theorem clockedWeaklyAutomatable_iff_toCookReckhow (S : ClockedEncodedCRSystem) :
    ClockedSystemWeaklyAutomatableOn S AllFormulaWords ↔
      WeaklyAutomatable S.toCookReckhowVerifier := by
  rw [weaklyAutomatable_iff_poly_distinguisher_sat_ref]
  constructor
  · rintro ⟨Q, prog, c, k, hauto⟩
    -- Build a `CorePolyTimeFn` distinguisher `D` on `pairProof x u`:
    -- run `prog` on `x` for `c * (|pairProof x u| + 1) ^ k + 1` steps, then check `Q.accepts`.
    have hx := core_unpackPair_fst core_id
    have hok := core_unpackPair_ok core_id
    have hcand := core_evalTransducerBounded (core_polyBudget c k) hx prog
    have hQ := core_runTotalBMProgBool Q.verifier.total
      (core_pairProof_of (core_pair (core_const [false]) hx) hcand)
    have hDcore : CorePolyTimeFn (fun z => [
        match unpackPairProof z with
        | none => false
        | some (x, _) =>
            let pf := (evalTransducer prog x (c * (z.length + 1) ^ k + 1)).getD []
            Q.verifier.accepts (pairWord [false] x) pf]) := by
      refine (core_ite hok hQ (core_const [false])).of_eq fun z => ?_
      rcases hu : unpackPairProof z with _ | ⟨x, u⟩
      · simp
      · dsimp only [ClockedVerifierFor.accepts]
        have hbud : (List.replicate (c * (z.length + 1) ^ k) true).length + 1 =
            c * (z.length + 1) ^ k + 1 := by simp
        simp only [Option.isSome_some, List.head?_cons, beq_self_eq_true, ↓reduceIte,
          hbud, pairProof_length, pairWord_length]
        congr 1
        exact decide_eq_some_true_eq_beq _
    refine ⟨_, corePolyTimeFn_bool_to_inP hDcore, fun x u hsat => ?_, fun x π u hlen hacc => ?_⟩
    · dsimp only
      rw [unpackPairProof_pairProof]
      dsimp only
      cases hq : Q.verifier.accepts (pairWord [false] x)
          ((evalTransducer prog x (c * ((pairProof x u).length + 1) ^ k + 1)).getD []) with
      | false => rfl
      | true =>
          have hco := Q.verifier.accepts_sound hq
          rw [taggedUnsatWord_plainWord, coSatWord_eq_true_iff] at hco
          rw [hsat] at hco
          cases hco
    · dsimp only
      rw [unpackPairProof_pairProof]
      dsimp only
      have hSacc : S.verifier.accepts (pairWord [false] x) π = true :=
        (S.toCookReckhowVerifier_accepts x π).mp hacc
      obtain ⟨pfQ, hpfQ_acc, hpfQ_ev⟩ := hauto x π trivial hSacc
      have hbud_le : c * (x.length + π.length + 1) ^ k ≤ c * ((pairProof x u).length + 1) ^ k + 1 := by
        have h1 : x.length + π.length + 1 ≤ (pairProof x u).length + 1 := by
          simp only [pairProof_length]; omega
        have h2 := Nat.mul_le_mul_left c (Nat.pow_le_pow_left h1 k)
        omega
      have hev2 : evalTransducer prog x (c * ((pairProof x u).length + 1) ^ k + 1) = some pfQ := by
        rw [evalTransducer_spec] at hpfQ_ev ⊢
        obtain ⟨t, ht, fin, hex, ho⟩ := hpfQ_ev
        exact ⟨t, Nat.le_trans ht hbud_le, fin, hex, ho⟩
      rw [hev2]
      exact hpfQ_acc
  · intro hDist
    obtain ⟨Q, hSim, prog, cQ, kQ, hAutoQ⟩ :=
      (weaklyAutomatable_iff_poly_distinguisher_sat_ref S.toCookReckhowVerifier).mpr hDist
    obtain ⟨cS, kS, hOpt⟩ := OptimalProofSystems.pSimulates_imp_optimalSimulates hSim
    refine ⟨ofCookReckhowVerifier Q, prog, cQ * (cS + 2) ^ kQ, (kS + 1) * kQ,
      fun x pfOpt _ hacc => ?_⟩
    obtain ⟨πQ, hπQ_len, hπQ_acc⟩ := hOpt x pfOpt ((S.toCookReckhowVerifier_accepts x pfOpt).mpr hacc)
    obtain ⟨pfQ, hpfQ_acc, hpfQ_ev⟩ := hAutoQ x πQ hπQ_acc
    refine ⟨pfQ, (ofCookReckhowVerifier_accepts_plainWord Q x pfQ).mpr hpfQ_acc, ?_⟩
    rw [evalTransducer_spec] at hpfQ_ev ⊢
    obtain ⟨t, ht, fin, hex, ho⟩ := hpfQ_ev
    refine ⟨t, le_trans ht ?_, fin, hex, ho⟩
    set M := x.length + pfOpt.length + 1
    have hM1 : 1 ≤ M := by omega
    have hM_le : M ≤ M ^ (kS + 1) := by
      calc M = M ^ 1 := (Nat.pow_one M).symm
        _ ≤ M ^ (kS + 1) := Nat.pow_le_pow_right hM1 (Nat.succ_pos kS)
    have hM_kS : M ^ kS ≤ M ^ (kS + 1) := Nat.pow_le_pow_right hM1 (Nat.le_succ kS)
    have hsum : x.length + πQ.length + 1 ≤ (cS + 2) * M ^ (kS + 1) := by
      have h1 : x.length + 1 ≤ M ^ (kS + 1) := le_trans (by omega) hM_le
      have h2 : πQ.length ≤ cS * M ^ (kS + 1) := le_trans hπQ_len (Nat.mul_le_mul_left cS hM_kS)
      have h3 : (cS + 2) * M ^ (kS + 1) = cS * M ^ (kS + 1) + 2 * M ^ (kS + 1) := by ring
      omega
    have hpow := Nat.pow_le_pow_left hsum kQ
    rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
    calc cQ * (x.length + πQ.length + 1) ^ kQ
        ≤ cQ * ((cS + 2) ^ kQ * M ^ ((kS + 1) * kQ)) := Nat.mul_le_mul_left cQ hpow
      _ = cQ * (cS + 2) ^ kQ * M ^ ((kS + 1) * kQ) := (Nat.mul_assoc _ _ _).symm

/-- Exact equivalence for `ofCookReckhowVerifier V`: weak automatability of `ofCookReckhowVerifier V`
on `AllFormulaWords` is equivalent to live `WeaklyAutomatable V`. -/
theorem clockedWeaklyAutomatable_ofCookReckhow_iff (V : CookReckhowVerifier) :
    ClockedSystemWeaklyAutomatableOn (ofCookReckhowVerifier V) AllFormulaWords ↔
      WeaklyAutomatable V := by
  rw [clockedWeaklyAutomatable_iff_toCookReckhow,
    weaklyAutomatable_iff_poly_distinguisher_sat_ref,
    weaklyAutomatable_iff_poly_distinguisher_sat_ref]
  constructor
  · rintro ⟨D, hD, hsat, href⟩
    exact ⟨D, hD, hsat, fun x π u hl hacc =>
      href x π u hl ((ofCookReckhowVerifier V).toCookReckhowVerifier_accepts x π |>.mpr
        ((ofCookReckhowVerifier_accepts_plainWord V x π).mpr hacc))⟩
  · rintro ⟨D, hD, hsat, href⟩
    exact ⟨D, hD, hsat, fun x π u hl hacc =>
      href x π u hl ((ofCookReckhowVerifier_accepts_plainWord V x π).mp
        (((ofCookReckhowVerifier V).toCookReckhowVerifier_accepts x π).mp hacc))⟩

/-- **Layer 2 Complexity-Theoretic Anti-Collapse (`P ≠ NP` Refutes Clocked Resolution
Automatability):**
Under `¬ SATCertificate.InP SATCertificate.satWord`, `clockedDagResCRSystem` is NOT automatable on
`AllFormulaWords` (via live Atserias–Müller `automating_resolution_is_np_hard`). -/
theorem not_clockedAutomatable_dagRes_of_p_ne_np
    (hPneNP : ¬ SATCertificate.InP SATCertificate.satWord) :
    ¬ ClockedSystemAutomatableOn clockedDagResCRSystem AllFormulaWords :=
  fun h => hPneNP (automating_resolution_is_np_hard
    ((clockedAutomatable_ofCookReckhow_iff dagResVerifier).mp h))

/-! ### Layer 3: Unconditional Cantor Diagonal Anti-Collapse -/

/-- **Layer 3 Cantor Diagonal Anti-Collapse (`BMPolyTimeFn` & `InBM_P`):**
1. There exists a language `L ∉ ClockedAlternationCore.InBM_P` (`exists_not_inBM_P`).
2. There exists a binary word transducer `g : BWord → BWord` with `|g x| ≤ 1` everywhere that is
   NOT computable by any clocked `BMPolyTimeFn`—demonstrating that clocked `BMPolyTimeFn` proof
   translators (`ClockedEncodedCRSystem.PSimulates`) do not collapse to arbitrary length-bounded
   Lean functions! -/
theorem cantor_anti_collapse_bmPolyTimeFn :
    (∃ L : BWord → Bool, ¬ PNP.ClockedAlternationCore.InBM_P L) ∧
    (∃ g : BWord → BWord, (∀ x : BWord, (g x).length ≤ 1) ∧ ¬ BMPolyTimeFn g) := by
  obtain ⟨L, hL⟩ := exists_not_inBM_P
  refine ⟨⟨L, hL⟩, ⟨fun x => [L x], fun _ => Nat.le_refl 1, fun hbm => ?_⟩⟩
  exact hL ((corePolyTimeBool_iff_inBM_P L).mp ((corePolyTimeFn_iff_bmPolyTimeFn _).mpr hbm))

/-- **Unified M1 Soundness & Anti-Collapse Summary:**
Bundles all primary and co-defect refutations, the constructive `0`-step `clockedQStarCRSystem`,
and all three layers of unconditional anti-collapse. -/
theorem m1_clocked_proof_analysis_refutation_and_anti_collapse_summary :
    (∀ S Dom, SystemAutomatableOn S Dom) ∧
    (∀ S Dom, SystemWeaklyAutomatableOn S Dom) ∧
    (∀ Q sFn, Nonempty (PAPDecider Q sFn)) ∧
    (∀ EF, Nonempty (EFExtractionWitness EF)) ∧
    oracleUnsatSystem.PolyBounded ∧
    (∀ Q sFn, Nonempty (ClockedPAPDecider (clockedQStarCRSystem Q) sFn)) ∧
    (∀ D : ClockedPAPDecider clockedDagResCRSystem (fun n => 500 * n ^ 3), D.k ≠ 0) ∧
    (¬ SATCertificate.InP SATCertificate.satWord →
      ¬ ClockedSystemAutomatableOn clockedDagResCRSystem AllFormulaWords) ∧
    (∃ g : BWord → BWord, (∀ x : BWord, (g x).length ≤ 1) ∧ ¬ BMPolyTimeFn g) :=
  ⟨aadk25_unclocked_systemAutomatableOn_collapses_all,
   aadk25_unclocked_systemWeaklyAutomatableOn_collapses_all,
   aadk25_unclocked_papDecider_collapses_all,
   aadk25_unclocked_efExtractionWitness_collapses_all,
   aadk25_oracleUnsatSystem_polyBounded,
   fun Q sFn => ⟨clockedQStarPAPDecider Q sFn⟩,
   no_const_time_clockedPAPDecider_dagRes_cubic,
   not_clockedAutomatable_dagRes_of_p_ne_np,
   cantor_anti_collapse_bmPolyTimeFn.2⟩

end ThreeLayerAntiCollapse

end PNP.ClockedAADK25ProofAnalysisRefutationAndCore
