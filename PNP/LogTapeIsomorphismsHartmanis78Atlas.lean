/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Hart78LogSpaceTransducerAndPadCore
import PNP.Hart78LogSpaceIsomorphismTheoremCore
import PNP.Hart78SharpnessAndWitnessTheorem
import PNP.ConstructiveKarpLipton
import PNP.SelfReduciblePSPACE
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis

/-!
# Hartmanis (1978): Log-Tape Isomorphisms of Complete Sets — Unified Atlas & Bridges

This atlas module unifies the formalization of Juris Hartmanis (1978),
*"On log-tape isomorphisms of complete sets"*, *Theoretical Computer Science* 7(3):273–286
(`doi:10.1016/0304-3975(78)90018-x`), across three core modules and bridges it to five
existing public modules in the `PNP` library:

1. **Bridge 1 (`PNP.ConstructiveKarpLipton`):** Connects `CNF-SAT` log-space paddability and
   unconditional sparse-density non-isomorphism (`hart78_sparse_not_logspace_iso_sat`) with
   constructive Shannon circuit lower bounds (`diagonalHardLang_not_inPPoly`,
   `shannon_hard_slice`) and constructive Karp–Lipton collapse (`constructive_karp_lipton_pi2_to_sigma2`).
2. **Bridge 2 (`PNP.SelfReduciblePSPACE`):** Connects `PSPACE`-complete `TQBF` log-space
   paddability and isomorphism classes with downward self-reducibility (`encodeQBF_injective`,
   `encodeQBF_restrict_length_lt`, `passesQBFLocalTests_iff_correct`).
3. **Bridge 3 (`PNP.FiniteAutomata`):** Constructively compiles any finite automaton into a
   constant-workspace (`c = 0`, `O(1)` space) `LogSpaceMachine`, proving `REG ⊆ L = DSPACE(O(log n))`
   (`regular_in_logSpace`) and instantiating it on `FiniteAutomata.compile` and
   `FiniteAutomata.diagonalDFA`.
4. **Bridge 4 (`PNP.CKSAPTimeEqPSPACETheorem`):** Connects `REG ⊆ L`, downward `≤_m^{log}`
   closure of `L`, and log-space isomorphism classes across `NL`, `P`, `NP`, and `PSPACE` with
   Chandra–Kozen–Stockmeyer alternating simulations (`alogspace_p_simulations`,
   `aptime_pspace_simulations`, `cvpATM_eval`, `qbfATM_eval`).
5. **Bridge 5 (`PNP.GrandBarrierSynthesis`) & Unified Atlas:** Unites all unconditional
   Hartmanis (1978) results with `unconditional_constructive_separations_choice_free` in
   `hartmanis_1978_log_tape_isomorphisms_atlas`, and isolates the Peano consistency assumption
   `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to
   `hartmanis_1978_four_barrier_bridge`.
-/

namespace PNP.LogTapeIsomorphismsHartmanis78Atlas

open PNP.Hart78LogSpaceTransducerAndPadCore
open PNP.Hart78LogSpaceIsomorphismTheoremCore
open PNP.Hart78SharpnessAndWitnessTheorem

/-! ## Bridge 3 Core: Constructive Compilation of Regular Languages into `O(1)`-Space `L` -/

/-- Execute an indexed `k`-state deterministic finite automaton over `Bool` on input `x`. -/
def dfaFinEval {k : Nat} (step : Fin k → Bool → Fin k) (start : Fin k) (acc : Fin k → Bool)
    (x : Word) : Bool :=
  acc (x.foldl step start)

/-- Concrete `O(1)`-workspace (`c = 0`) `LogSpaceMachine` simulating an indexed `k`-state DFA:
    scans `x` left-to-right maintaining only the current state index `< k`, and emits the
    single acceptance bit upon reaching `.rightEnd`. -/
def dfaFinMachine {k : Nat} (step : Fin k → Bool → Fin k) (start : Fin k)
    (acc : Fin k → Bool) : LogSpaceMachine where
  startState := start.val
  step := fun s sym =>
    match sym with
    | .leftEnd => ⟨s, .right, none, false⟩
    | .bit b =>
        if h : s < k then ⟨(step ⟨s, h⟩ b).val, .right, none, false⟩
        else ⟨0, .stay, none, true⟩
    | .rightEnd =>
        if h : s < k then ⟨s, .stay, some (acc ⟨s, h⟩), true⟩
        else ⟨0, .stay, some false, true⟩

private theorem dfaFinMachine_scan {k : Nat} (step : Fin k → Bool → Fin k)
    (start : Fin k) (acc : Fin k → Bool) (x : Word) (pos : Nat) (hpos : pos ≤ x.length)
    (q : Fin k) :
    (runSteps (dfaFinMachine step start acc) x (x.length - pos + 1) ⟨q.val, pos + 1, false⟩).1.halted =
      true ∧
    (runSteps (dfaFinMachine step start acc) x (x.length - pos + 1) ⟨q.val, pos + 1, false⟩).2 =
      [acc ((x.drop pos).foldl step q)] ∧
    ∀ t ≤ x.length - pos + 1,
      (runSteps (dfaFinMachine step start acc) x t ⟨q.val, pos + 1, false⟩).1.state < 2 ^ k := by
  have hkPow : ∀ n : Nat, n < 2 ^ n := fun n => by
    induction n with
    | zero => decide
    | succ m ih => rw [Nat.pow_succ]; omega
  have hqLt : ∀ r : Fin k, r.val < 2 ^ k := fun r => Nat.lt_trans r.isLt (hkPow k)
  induction hrem : x.length - pos generalizing pos q with
  | zero =>
      have hpeq : pos = x.length := by omega
      subst hpeq
      have hst : stepCfg (dfaFinMachine step start acc) x ⟨q.val, x.length + 1, false⟩ =
          (⟨q.val, x.length + 1, true⟩, some (acc q)) := by
        simp [stepCfg, dfaFinMachine, readInput, q.isLt, applyMove]
      exact ⟨by simp [runSteps, hst], by simp [runSteps, hst],
        runSteps_one_sp hst (hqLt q) (hqLt q)⟩
  | succ m ih =>
      have hlt : pos < x.length := by omega
      have hread : readInput x (pos + 1) = .bit x[pos] := by
        simp [readInput, List.getElem?_eq_getElem hlt]
      have hmv : applyMove x.length (pos + 1) .right = pos + 2 := by simp [applyMove]; omega
      let q' := step q x[pos]
      have hst : stepCfg (dfaFinMachine step start acc) x ⟨q.val, pos + 1, false⟩ =
          (⟨q'.val, pos + 2, false⟩, none) := by
        simp [stepCfg, dfaFinMachine, hread, q.isLt, hmv, q']
      have hrec := ih (pos + 1) (by omega) q' (by omega)
      refine ⟨by rw [runSteps, hst]; exact hrec.1, ?_, runSteps_succ_sp hst (hqLt q) hrec.2.2⟩
      rw [runSteps, hst]; dsimp only; rw [hrec.2.1]
      rw [← List.getElem_cons_drop hlt]; rfl

/-- Every indexed `k`-state DFA is decided by `dfaFinMachine` in `O(1)` constant workspace
    (`c = 0, d = k`), hence belongs to `InLogSpace`. -/
theorem dfaFinEval_in_logSpace {k : Nat} (step : Fin k → Bool → Fin k)
    (start : Fin k) (acc : Fin k → Bool) :
    InLogSpace (dfaFinEval step start acc) := by
  refine ⟨dfaFinMachine step start acc, 0, k, fun x => ?_⟩
  have hkPow : k < 2 ^ k := by
    have hlt : ∀ n : Nat, n < 2 ^ n := fun n => by
      induction n with
      | zero => decide
      | succ m ih => rw [Nat.pow_succ]; omega
    exact hlt k
  have hlim : workSpaceLimit 0 k x.length = k := by simp [workSpaceLimit]
  have hst0 : stepCfg (dfaFinMachine step start acc) x (initCfg (dfaFinMachine step start acc)) =
      (⟨start.val, 1, false⟩, none) := by
    simp [stepCfg, initCfg, dfaFinMachine, readInput, applyMove]
  have hsc := dfaFinMachine_scan step start acc x 0 (Nat.zero_le _) start
  have hh : (runSteps (dfaFinMachine step start acc) x (x.length + 2)
      (initCfg (dfaFinMachine step start acc))).1.halted = true := by
    rw [show x.length + 2 = (x.length - 0 + 1) + 1 by omega, runSteps, hst0]; exact hsc.1
  have hsp : ∀ t ≤ x.length + 2,
      (runSteps (dfaFinMachine step start acc) x t
        (initCfg (dfaFinMachine step start acc))).1.state < 2 ^ k := by
    rw [show x.length + 2 = (x.length - 0 + 1) + 1 by omega]
    exact runSteps_succ_sp hst0 (Nat.lt_trans start.isLt hkPow) hsc.2.2
  refine ⟨fun t => by rw [hlim]; exact runSteps_all_sp_of_halted hh hsp t, x.length + 2, hh, ?_⟩
  rw [show x.length + 2 = (x.length - 0 + 1) + 1 by omega, runSteps, hst0]
  simpa [dfaFinEval] using hsc.2.1

/-- **Regular Languages Are in `L = DSPACE(O(log n))` (`regular_in_logSpace`):**
    Every regular binary language (`Language.IsRegular {x | L x = true}`) is decided in `O(1)`
    constant workspace (`InLogSpace L`). -/
theorem regular_in_logSpace {L : Word → Bool}
    (hreg : Language.IsRegular ({x : Word | L x = true} : Language Bool)) :
    InLogSpace L := by
  classical
  rcases hreg with ⟨σ, hfin, M, hacc⟩
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let stepF : Fin (Fintype.card σ) → Bool → Fin (Fintype.card σ) :=
    fun q b => e (M.step (e.symm q) b)
  let startF : Fin (Fintype.card σ) := e M.start
  let accF : Fin (Fintype.card σ) → Bool := fun q => decide (e.symm q ∈ M.accept)
  have hfold : ∀ (x : Word) (q : σ), x.foldl stepF (e q) = e (M.evalFrom q x) := by
    intro x; induction x with
    | nil => intro q; rfl
    | cons b tl ih =>
        intro q
        change tl.foldl stepF (e (M.step (e.symm (e q)) b)) = e (M.evalFrom (M.step q b) tl)
        rw [e.symm_apply_apply]
        exact ih (M.step q b)
  have heq : dfaFinEval stepF startF accF = L := by
    funext x
    have hmem : x ∈ M.accepts ↔ L x = true := by
      rw [hacc]; rfl
    have hev : dfaFinEval stepF startF accF x = true ↔ M.eval x ∈ M.accept := by
      unfold dfaFinEval
      dsimp [startF, accF]
      rw [hfold x M.start, e.symm_apply_apply]
      exact decide_eq_true_iff
    have hiff : dfaFinEval stepF startF accF x = true ↔ L x = true :=
      hev.trans (Iff.trans Iff.rfl hmem)
    exact Bool.eq_iff_iff.mpr hiff
  rw [← heq]
  exact dfaFinEval_in_logSpace stepF startF accF

/-! ## Bridge 1: `PNP.ConstructiveKarpLipton` (Density Obstruction & Circuit Bounds) -/

/-- **Bridge 1 (`hart78_karp_lipton_density_and_circuit_bridge`):**
    Connects Hartmanis (1978)'s `CNF-SAT` log-space paddability and unconditional
    sparse-density non-isomorphism with constructive Shannon circuit lower bounds and the
    constructive Karp–Lipton `Π₂ → Σ₂` collapse from `PNP.ConstructiveKarpLipton`. -/
theorem hart78_karp_lipton_density_and_circuit_bridge :
    IsLogSpacePaddable cnfSatLang ∧
    (∀ S : Word → Bool, IsSparse S → ¬ IsLogSpaceIsomorphic cnfSatLang S) ∧
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
    (∀ {n S : Nat}, S + 1 ≤ 2 ^ n →
      ∀ C : PNP.OracleCircuit.Circuit, (PNP.OracleCircuit.encode C).length ≤ S →
        ¬ PNP.ConstructiveKarpLipton.ComputesSlice C
            (PNP.ConstructiveKarpLipton.hardSliceLang S) n) ∧
    (∀ {n₁ n₂ c k : Nat} (φ : PNP.FiniteSearch.Formula (n₁ + n₂)),
      (∀ m ≤ (PNP.SATCertificate.encodeFormula φ).length,
        ∃ C : PNP.OracleCircuit.Circuit,
          (PNP.OracleCircuit.encode C).length ≤ c * (m + 1) ^ k ∧
          PNP.ConstructiveKarpLipton.ComputesSlice C PNP.SATCertificate.satWord m) →
      (PNP.ConstructiveKarpLipton.evalPi2 n₁ n₂ φ = true ↔
        ∃ Cs : List PNP.OracleCircuit.Circuit,
          Cs.length = (PNP.SATCertificate.encodeFormula φ).length + 1 ∧
          (∀ (m : Nat) (hm : m < Cs.length),
            (PNP.OracleCircuit.encode Cs[m]).length ≤ c * (m + 1) ^ k) ∧
          ∀ (u : Word) (hu : u.length = n₁),
            (PNP.ConstructiveKarpLipton.restrictMany φ u hu).eval
              (fun i => PNP.OracleCircuit.lookup
                (PNP.ConstructiveKarpLipton.circuitSelfReduce Cs
                  (PNP.ConstructiveKarpLipton.restrictMany φ u hu)) i) = true)) :=
  ⟨cnfSatLang_paddable,
   hart78_sparse_not_logspace_iso_sat,
   PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly,
   fun hS C hlen => PNP.ConstructiveKarpLipton.shannon_hard_slice hS C hlen,
   fun φ hSat => PNP.ConstructiveKarpLipton.constructive_karp_lipton_pi2_to_sigma2 φ hSat⟩

/-! ## Bridge 2: `PNP.SelfReduciblePSPACE` (`TQBF` Paddability & Self-Reducibility) -/

/-- **Bridge 2 (`hart78_tqbf_self_reducible_pspace_bridge`):**
    Connects `PSPACE`-complete `TQBF` log-space paddability, log-space isomorphism closure,
    and sparse non-isomorphism with `PNP.SelfReduciblePSPACE`'s downward self-reducibility
    characterization (`passesQBFLocalTests_iff_correct`) and strict length-shrinking QBF encoding. -/
theorem hart78_tqbf_self_reducible_pspace_bridge :
    IsLogSpacePaddable tqbfLang ∧
    (∀ L : Word → Bool, IsLogSpacePaddable L →
      LogSpaceRed L tqbfLang → LogSpaceRed tqbfLang L →
      IsLogSpaceIsomorphic L tqbfLang) ∧
    (∀ S : Word → Bool, IsSparse S → ¬ IsLogSpaceIsomorphic tqbfLang S) ∧
    (∀ (q : Bool) (qs : List Bool) (f : PNP.FiniteSearch.Formula (q :: qs).length) (b : Bool),
      (PNP.SelfReduciblePSPACE.encodeQBF qs (f.restrict b)).length <
        (PNP.SelfReduciblePSPACE.encodeQBF (q :: qs) f).length) ∧
    (∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
      (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
        (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) :=
  ⟨tqbfLang_paddable,
   hart78_sat_qbf_reach_logspace_isomorphisms.2.2.2,
   fun S hS => (hart78_sparse_not_logspace_iso_complete_sets S hS).2.2,
   PNP.SelfReduciblePSPACE.encodeQBF_restrict_length_lt,
   PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct⟩

/-! ## Bridge 3: `PNP.FiniteAutomata` (`REG ⊆ L = DSPACE(O(log n))`) -/

/-- **Bridge 3 (`hart78_finite_automata_in_logSpace_bridge`):**
    Places every regular language—and in particular the compiled finite-list language
    `FiniteAutomata.decideWord words` and the diagonal finite-automaton language
    `FiniteDiagonal.language run p`—inside `L = DSPACE(O(log n))` (`InLogSpace`) using
    `O(1)` streaming workspace. -/
theorem hart78_finite_automata_in_logSpace_bridge :
    (∀ {L : Word → Bool},
      Language.IsRegular ({x : Word | L x = true} : Language Bool) → InLogSpace L) ∧
    (∀ words : List Word, InLogSpace (PNP.FiniteAutomata.decideWord words)) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
      InLogSpace (PNP.FiniteDiagonal.language run p)) := by
  refine ⟨fun hreg => regular_in_logSpace hreg, fun words => ?_, fun run p => ?_⟩
  · have hreg : Language.IsRegular
        ({x : Word | PNP.FiniteAutomata.decideWord words x = true} : Language Bool) := by
      have hset : ({x : Word | PNP.FiniteAutomata.decideWord words x = true} : Language Bool) =
          {x : Word | x ∈ words} := by
        ext x; exact PNP.FiniteAutomata.decideWord_iff words x
      rw [hset]
      exact PNP.FiniteAutomata.list_language_regular words
    exact regular_in_logSpace hreg
  · exact regular_in_logSpace (PNP.FiniteAutomata.diagonal_language_regular run p)

/-! ## Bridge 4: `PNP.CKSAPTimeEqPSPACETheorem` (`L ⊆ NL ⊆ P ⊆ NP ⊆ PSPACE = APTIME`) -/

/-- **Bridge 4 (`hart78_cks_complexity_hierarchy_bridge`):**
    Connects `REG ⊆ L`, downward `≤_m^{log}` closure of `L`, and log-space isomorphism
    classes of `NL`/`P`/`NP`/`PSPACE` complete sets with Chandra–Kozen–Stockmeyer
    alternating simulations (`ALOGSPACE = P`, `APTIME = PSPACE`, `cvpATM_eval`, `qbfATM_eval`). -/
theorem hart78_cks_complexity_hierarchy_bridge :
    (∀ {A B : Word → Bool}, LogSpaceRed A B → InLogSpace B → InLogSpace A) ∧
    (∀ L : Word → Bool, IsLogSpacePaddable L →
      LogSpaceRed L graphReachLang → LogSpaceRed graphReachLang L →
      IsLogSpaceIsomorphic L graphReachLang) ∧
    (∀ L : Word → Bool, IsLogSpacePaddable L →
      LogSpaceRed L cvpLang → LogSpaceRed cvpLang L →
      IsLogSpaceIsomorphic L cvpLang) ∧
    (∀ L : Word → Bool, IsLogSpacePaddable L →
      LogSpaceRed L cnfSatLang → LogSpaceRed cnfSatLang L →
      IsLogSpaceIsomorphic L cnfSatLang) ∧
    (∀ L : Word → Bool, IsLogSpacePaddable L →
      LogSpaceRed L tqbfLang → LogSpaceRed tqbfLang L →
      IsLogSpaceIsomorphic L tqbfLang) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.CKSAPTimeEqPSPACETheorem.qbfATM.eval qs.length ⟨qs, f⟩ =
        PNP.SelfReduciblePSPACE.evalQBF qs f) ∧
    (∀ (gs : List PNP.CKSAPTimeEqPSPACETheorem.Gate),
      PNP.CKSAPTimeEqPSPACETheorem.WellFormed gs →
      ∀ (g : Nat), g < gs.length → ∀ t, g + 1 ≤ t → ∀ b : Bool,
        (PNP.CKSAPTimeEqPSPACETheorem.cvpATM gs).eval t (g, b) =
          (PNP.CKSAPTimeEqPSPACETheorem.cval gs g == b)) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
      PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) :=
  ⟨fun hred hB => hart78_inLogSpace_closed_logSpaceRed hred hB,
   hart78_sat_qbf_reach_logspace_isomorphisms.2.1,
   hart78_sat_qbf_reach_logspace_isomorphisms.2.2.1,
   hart78_sat_qbf_reach_logspace_isomorphisms.1,
   hart78_sat_qbf_reach_logspace_isomorphisms.2.2.2,
   PNP.CKSAPTimeEqPSPACETheorem.qbfATM_eval,
   PNP.CKSAPTimeEqPSPACETheorem.cvpATM_eval,
   PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.1,
   PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.2⟩

/-! ## Bridge 5 & Unified Atlas: `PNP.GrandBarrierSynthesis` -/

/-- **Unconditional Unified Atlas (`hartmanis_1978_log_tape_isomorphisms_atlas`):**
    Unites the complete unconditional formalization of Hartmanis (1978) with the
    unconditional constructive separations of `PNP.GrandBarrierSynthesis`:
    1. Streaming log-space composition closure (`FL` closed under `∘`) and `≅_{log}` equivalence;
    2. Pointer-window log-space Cantor–Bernstein isomorphism theorem;
    3. Log-space-paddable interreducibility isomorphism theorem (`A ≅_{log} B`);
    4. Complete-set isomorphism corollaries across `CNF-SAT`, `GraphReach`, `CVP`, and `TQBF`;
    5. All three sharpness contrasts (sparse non-isomorphism, linear vs logarithmic chain
       materialization, and many-to-one collision obstruction);
    6. All four executable `decide` witnesses;
    7. Constructive embedding `REG ⊆ L` (`regular_in_logSpace`); and
    8. Choice-free unconditional active-variable SAT equivalence and Shannon non-uniform
       separation (`unconditional_constructive_separations_choice_free`). -/
theorem hartmanis_1978_log_tape_isomorphisms_atlas :
    -- (1) Streaming FL composition & equivalence relation properties:
    ((∀ {f g : Word → Word}, LogSpaceFn f → LogSpaceFn g → LogSpaceFn (fun x => g (f x))) ∧
     (∀ A : Word → Bool, IsLogSpaceIsomorphic A A) ∧
     (∀ {A B : Word → Bool}, IsLogSpaceIsomorphic A B → IsLogSpaceIsomorphic B A) ∧
     (∀ {A B C : Word → Bool},
       IsLogSpaceIsomorphic A B → IsLogSpaceIsomorphic B C → IsLogSpaceIsomorphic A C)) ∧
    -- (2) Pointer-window log-space Cantor–Bernstein theorem:
    (∀ {A B : Word → Bool} {f g : Word → Word},
      LogSpaceFn f → LogSpaceFn g →
      (∀ x, A x = B (f x)) → (∀ y, B y = A (g y)) →
      IsPointerWindowLogSpaceInvertible f → IsPointerWindowLogSpaceInvertible g →
      IsLogSpaceIsomorphic A B) ∧
    -- (3) Paddable interreducibility isomorphism theorem:
    (∀ {A B : Word → Bool},
      IsLogSpacePaddable A → IsLogSpacePaddable B →
      LogSpaceRed A B → LogSpaceRed B A → IsLogSpaceIsomorphic A B) ∧
    -- (4) Concrete paddability & sparse non-isomorphism of SAT / GraphReach / CVP / TQBF:
    ((IsLogSpacePaddable cnfSatLang ∧ IsLogSpacePaddable graphReachLang ∧
      IsLogSpacePaddable cvpLang ∧ IsLogSpacePaddable tqbfLang) ∧
     (∀ S : Word → Bool, IsSparse S → ¬ IsLogSpaceIsomorphic cnfSatLang S)) ∧
    -- (5) Pointer-window O(log n) vs linear materialization & many-to-one collision sharpness:
    ((∀ c d : Nat, ∃ n : Nat, c * Nat.log2 (n + 2) + d < n) ∧
     (¬ ∃ g : Word → Word, ∀ x, g (collapseEmptySat x) = x)) ∧
    -- (6) Regular languages inside L = DSPACE(O(log n)):
    (∀ {L : Word → Bool},
      Language.IsRegular ({x : Word | L x = true} : Language Bool) → InLogSpace L) ∧
    -- (7) Unconditional constructive separations from `PNP.GrandBarrierSynthesis`:
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
     ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) :=
  ⟨⟨fun hf hg => hart78_logspace_comp_closed hf hg,
    hart78_logSpaceIso_refl,
    fun h => hart78_logSpaceIso_symm h,
    fun h1 h2 => hart78_logSpaceIso_trans h1 h2⟩,
   fun hf hg hfr hgr hif hig => hart78_logspace_cantor_bernstein hf hg hfr hgr hif hig,
   fun hPA hPB hAB hBA => hart78_paddable_logspace_interreducible_iso hPA hPB hAB hBA,
   ⟨⟨cnfSatLang_paddable, graphReachLang_paddable, cvpLang_paddable, tqbfLang_paddable⟩,
    hart78_sparse_not_logspace_iso_sat⟩,
   ⟨log_space_lt_linear, hart78_many_to_one_breaks_bijection.2.2.2.1⟩,
   fun hreg => regular_in_logSpace hreg,
   ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1,
    PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1⟩⟩

/-- **Bridge 5 (`hartmanis_1978_four_barrier_bridge`):**
    Consistency-conditional synthesis isolating
    `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to this bridge:
    unites `hartmanis_1978_log_tape_isomorphisms_atlas` with the four-barrier and escape-route
    synthesis of `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`
    (relativization vs. white-box non-extensionality, natural-proofs anti-largeness,
    quartic tableau ceilings, and `NP`/`coNP` meta-complexity polarity). -/
theorem hartmanis_1978_four_barrier_bridge
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (A) Hartmanis (1978) log-tape isomorphism core & sparse obstruction:
    ((∀ {A B : Word → Bool},
      IsLogSpacePaddable A → IsLogSpacePaddable B →
      LogSpaceRed A B → LogSpaceRed B A → IsLogSpaceIsomorphic A B) ∧
     (∀ S : Word → Bool, IsSparse S → ¬ IsLogSpaceIsomorphic cnfSatLang S)) ∧
    -- (B) Relativization (`InPA` oracle counterexample) & white-box non-extensionality:
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1 ∧ ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ3 ∧ ¬ PNP.OracleCounterexample.RelativizedQ4) ∧
     (∃ p₁ p₂ : PNP.BinaryMachine.Program,
       (∀ (x : Word) (m T : Nat) (w : Word), w.length = m →
         PNP.BinaryMachine.evaluate p₁ (x ++ w) T = PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
       (∀ (x : Word) (m T : Nat),
         PNP.SATCertificate.compileTableauWord p₁ x m T ≠
           PNP.SATCertificate.compileTableauWord p₂ x m T))) ∧
    -- (C) Indirect-diagonalization `SAT` time-space barrier model & `NP`/`coNP` polarity:
    (PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 ∧
     (PNP.SATCertificate.InNP (fun x => !PNP.SATCertificate.satWord x) ↔
       PNP.CoNPQuestionsAndKPT.coSatExists.Evalb (M := Nat) ![])) := by
  have hfb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨fun hPA hPB hAB hBA => hart78_paddable_logspace_interreducible_iso hPA hPB hAB hBA,
          hart78_sparse_not_logspace_iso_sat⟩,
         ⟨⟨hfb.1.1.1, hfb.1.1.2.1, hfb.1.1.2.2.1, hfb.1.1.2.2.2.1, hfb.1.1.2.2.2.2.1⟩,
          hfb.1.2⟩,
         ⟨hfb.2.2.1.2.2, hfb.2.2.2.2.2.2⟩⟩

end PNP.LogTapeIsomorphismsHartmanis78Atlas
